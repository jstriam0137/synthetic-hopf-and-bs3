{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimarySurvival where

private
  module JamesPairTransfer where
    -- Compare a James value after arbitrary right composition from S¹⁴.
    -- The hypothesis concerns the two-letter product of the adjoint
    -- of the left factor, after postcomposition by s.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.HITs.Susp using (north; south; merid)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ; botᵣ⁻)
    open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
    open import Cubical.HITs.Susp using (fromSusp→toΩ; toΩ→fromSusp; toSusp; ΩSuspAdjointIso)
    import Cubical.HITs.SetTruncation as S
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘; Ω→pres∙)
    open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
    import JamesOnSix as Six
    open S using (∣_∣₂)

    private
      down : {X : Pointed₀} {n : ℕ} → S₊∙ (suc (suc n)) →∙ X → S₊∙ (suc n) →∙ Ω X
      down {n = n} = fromSusp→toΩ {A = S₊∙ (suc n)}

      abstract
        natural : {X Y : Pointed₀} {n : ℕ} (a : X →∙ Y) (v : S₊∙ (suc (suc n)) →∙ X) →
          down (a ∘∙ v) ≡ Ω→ a ∘∙ down v
        natural {n = n} a v = →∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt (λ x → Ω→∘ a v (toSusp (S₊∙ (suc n)) x)))

    module On (Z : Pointed₀) (s : S₊∙ 5 →∙ Z)
              (h : Ω (S₊∙ 3) →∙ Ω (S₊∙ 5)) (a : S₊∙ 6 →∙ S₊∙ 3) where
      t : S₊∙ 5 →∙ Ω (S₊∙ 3)
      t = down a
      k = Ω→ s ∘∙ h
      Preserves = (x y : S₊ 5) →
        fst k (fst t x ∙ fst t y) ≡ fst k (fst t x) ∙ fst k (fst t y)

      read : {n : ℕ} → S₊∙ (suc (suc n)) →∙ S₊∙ 3 → S₊∙ (suc (suc n)) →∙ S₊∙ 5
      read f = toΩ→fromSusp (h ∘∙ down f)

      abstract
        align : {n : ℕ} (f : S₊∙ (suc (suc n)) →∙ S₊∙ 3) →
          botᵣ {A = S₊∙ 4} (suc n) (h ∘∙ botᵣ⁻ {A = S₊∙ 2} (suc n) f) ≡ read f
        align f = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

      private
        e = S.setTruncIso (ΩSuspAdjointIso {A = S₊∙ 13} {B = Z})
        f = k ∘∙ Ω→ a
        g = Ω→ s ∘∙ Ω→ (read a)

        letter : (x : S₊ 5) → fst k (fst t x) ≡ fst g (fst Six.σ x)
        letter x = cong (fst (Ω→ s)) (cong (λ u → fst u x) (sym (Iso.ret ΩSuspAdjointIso (h ∘∙ t))))

        agree : Preserves → (x y : S₊ 5) → fst f (Six.pair x y) ≡ fst g (Six.pair x y)
        agree p x y = cong (fst k) (Ω→pres∙ a (fst Six.σ x) (fst Six.σ y)) ∙ p x y
          ∙ cong₂ _∙_ (letter x) (letter y)
          ∙ sym (cong (fst (Ω→ s)) (Ω→pres∙ (read a) (fst Six.σ x) (fst Six.σ y))
            ∙ Ω→pres∙ s (fst (Ω→ (read a)) (fst Six.σ x)) (fst (Ω→ (read a)) (fst Six.σ y)))

        module At (v : S₊∙ 14 →∙ S₊∙ 6) where
          left : down (s ∘∙ read (a ∘∙ v)) ≡ f ∘∙ down v
          left = natural s (read (a ∘∙ v)) ∙ →∙Homogeneous≡ (isHomogeneousPath _ _)
            (funExt (λ x → cong (fst (Ω→ s)) (cong (λ w → fst w x)
              (Iso.ret ΩSuspAdjointIso (h ∘∙ down (a ∘∙ v))))
              ∙ cong (fst k) (cong (λ w → fst w x) (natural a v))))

          right : down (s ∘∙ (read a ∘∙ v)) ≡ g ∘∙ down v
          right = natural s (read a ∘∙ v) ∙ →∙Homogeneous≡ (isHomogeneousPath _ _)
            (funExt (λ x → cong (fst (Ω→ s)) (cong (λ w → fst w x) (natural (read a) v))))

      abstract
        compare : T.∥ Preserves ∥₁ → (v : S₊∙ 14 →∙ S₊∙ 6) →
          ∣ s ∘∙ read (a ∘∙ v) ∣₂ ≡ ∣ s ∘∙ (read a ∘∙ v) ∣₂
        compare r v = T.rec (S.squash₂ _ _) (λ p →
          sym (Iso.sec e ∣ s ∘∙ read (a ∘∙ v) ∣₂)
          ∙ cong (Iso.fun e) (cong ∣_∣₂ (At.left v)
              ∙ Six.On.compare Z f g (agree p) ∣ down v ∣₂
              ∙ cong ∣_∣₂ (sym (At.right v)))
          ∙ Iso.sec e ∣ s ∘∙ (read a ∘∙ v) ∣₂) r

private
  module JamesThreeSuspensions where
    -- Test equality after three suspensions by one postcomposition.
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.Susp using (north; south; merid; fromSusp→toΩ; toΩ→fromSusp; ΩSuspAdjointIso)
    open import Cubical.Foundations.HLevels using (isSetΠ)
    import Cubical.HITs.SetTruncation as T
    open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
    open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    import StemSeven.EtaPre as P
    open T using (∣_∣₂)

    Z = (Ω^ 3) (S₊∙ 8)

    private
      module LiftOne {X : Pointed₀} {m n : ℕ} (a : S₊∙ (suc (suc n)) →∙ X) where
        b = fromSusp→toΩ {A = S₊∙ (suc n)} a
        private
          abstract
            step : (f : S₊∙ (suc m) →∙ S₊∙ (suc n)) →
              a ∘∙ suspMap m f ≡ toΩ→fromSusp (b ∘∙ f)
            step f = cong (_∘∙ suspMap m f) (sym (Iso.sec (ΩSuspAdjointIso {A = S₊∙ (suc n)}) a))
              ∙ cong (toΩ→fromSusp b ∘∙_) (sym (P.With.to-normal f))
              ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
                , sym (rUnit refl))

        abstract
          lift : (f g : S₊∙ (suc m) →∙ S₊∙ (suc n)) →
            ∣ b ∘∙ f ∣₂ ≡ ∣ b ∘∙ g ∣₂ →
            ∣ a ∘∙ suspMap m f ∣₂ ≡ ∣ a ∘∙ suspMap m g ∣₂
          lift f g e = cong ∣_∣₂ (step f) ∙ cong (T.map toΩ→fromSusp) e ∙ cong ∣_∣₂ (sym (step g))

      module A = LiftOne {m = 15} {n = 6} (idfun∙ (S₊∙ 8))
      module B = LiftOne {m = 14} {n = 5} A.b
      module C = LiftOne {m = 13} {n = 4} B.b

    s : S₊∙ 5 →∙ Z
    s = C.b
    map = π'∘∙Hom 13 s

    private
      triple : S₊∙ 14 →∙ S₊∙ 5 → S₊∙ 17 →∙ S₊∙ 8
      triple f = suspMap 15 (suspMap 14 (suspMap 13 f))

      abstract
        step : (f g : S₊∙ 14 →∙ S₊∙ 5) →
          ∣ s ∘∙ f ∣₂ ≡ ∣ s ∘∙ g ∣₂ → ∣ triple f ∣₂ ≡ ∣ triple g ∣₂
        step f g q = cong ∣_∣₂ (sym (∘∙-idˡ (triple f))) ∙ A.lift (suspMap 14 (suspMap 13 f)) (suspMap 14 (suspMap 13 g))
          (B.lift (suspMap 13 f) (suspMap 13 g) (C.lift f g q)) ∙ cong ∣_∣₂ (∘∙-idˡ (triple g))

    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)

    E³ = compGroupHom (compGroupHom (suspMapπ'Hom {A = S₊∙ 5} 13)
           (suspMapπ'Hom {A = S₊∙ 6} 14)) (suspMapπ'Hom {A = S₊∙ 7} 15)

    abstract
      reflect : (x y : π' 14 (S₊∙ 5)) → fst map x ≡ fst map y → fst E³ x ≡ fst E³ y
      reflect = T.elim2 (λ _ _ → isSetΠ (λ _ → T.isSetPathImplicit)) step

-- The James comparison after three suspensions holds on every
-- right factor. In particular it applies to the lift of ησ, for
-- which the usual right naturality theorem is unavailable.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import PrimaryFactor using (d; equation; formula)
open import PrimaryImage using (V; primary)
open import PrimaryEpsilon using (read)
open import PrimaryCosets using (Lifts)
open import MuProduct using (μη²)
open import MuClassification using (Candidate)
open import ThirdJamesMark using (module L)
open import SuspensionComposition using (iterate)
import PrimaryCross
import PrimaryStable
import PrimaryEpsilon
import PrimaryCosets
import ThirdJamesMark
import JamesTest
private module Pair = JamesPairTransfer
private module U = JamesThreeSuspensions
import StemSeven.RimRunJames as Pairs
import FifthImage
open import Cubical.Relation.Nullary using (¬_)
import EleventhStemCandidate as E
import ElevenReversal as R
open import Cubical.Algebra.Group.Morphisms using (isMono)
import SixthCriterion
import NineQuotient
open import StableStems.Range using (module Stem)
open S using (∣_∣₂)

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module J = PrimaryEpsilon.On h p
  private
    H = J.H
    H₆ = L.H h 4

    module At (v : S₊∙ 14 →∙ S₊∙ 6) where
      pre : π' 6 (S₊∙ 3) → π' 14 (S₊∙ 3)
      pre = S.map (_∘∙ v)
      post : π' 6 (S₊∙ 5) → π' 14 (S₊∙ 5)
      post = S.map (_∘∙ v)
      Goal : π' 6 (S₊∙ 3) → Type₀
      Goal x = fst U.map (fst H (pre x)) ≡ fst U.map (post (fst H₆ x))

      module Rep (a : S₊∙ 6 →∙ S₊∙ 3) where
        module P = Pair.On U.Z U.s h a
        module B = PrimaryCross.Product P.k P.t
        abstract
          step : ∣ a ∣₂ ≡ d → Goal ∣ a ∣₂
          step r = cong (fst U.map) (cong ∣_∣₂ (P.align (a ∘∙ v)))
            ∙ P.compare (B.preserves P.t (cong (fst (L.Source.down 4)) r)) v
            ∙ cong (fst U.map) (cong post (cong ∣_∣₂ (sym (P.align a))))

      abstract
        uniform : (x : π' 6 (S₊∙ 3)) → x ≡ d → Goal x
        uniform = S.elim (λ _ → isSetΠ (λ _ → S.isSetPathImplicit)) Rep.step

        value : fst U.map (fst H (fst primary ∣ v ∣₂)) ≡ fst U.map (fst read ∣ v ∣₂)
        value = cong (fst U.map) (cong (fst H) (formula v)) ∙ uniform d refl
          ∙ cong (fst U.map) (cong post (ThirdJamesMark.On.mark h p d equation))

  abstract
    compare : (v : fst V) → fst U.E³ (fst J.H (fst primary v)) ≡ fst U.E³ (fst read v)
    compare = S.elim (λ _ → S.isSetPathImplicit) λ v →
      U.reflect (fst J.H (fst primary ∣ v ∣₂)) (fst read ∣ v ∣₂) (At.value v)

    stable : (v : fst V) → fst PrimaryStable.stable (fst J.H (fst primary v)) ≡
      fst PrimaryStable.stable (fst read v)
    stable v = cong (fst (iterate 16 7 3)) (compare v)

module At (c : Candidate) where
  module M = SixthCriterion.At c
  private
    module A = PrimaryStable.At c
    module With (u : fst V) (r : Lifts u) (h : JamesTest.James) (p : JamesTest.Agreement h) where
      module Test = A.On u r h p
      abstract
        result : M.Survives
        result = Test.survives (cong (PrimaryStable.Axis.project (Stem.G 9 0) (NineQuotient.at-eleven c))
          (On.stable h p u))

  abstract
    survives : M.Survives
    survives q = T.rec isProp⊥ (λ { (u , r) → T.rec isProp⊥
      (λ { (h , p) → With.result u r h p q }) Pairs.extension }) PrimaryCosets.exists

    six : ¬ (M.at-six ≡ 1π' 17)
    six p = survives (FifthImage.reflect M.z p)

    sufficient : M.Separate → ¬ (μη² ≡ 1π' 24)
    sufficient = M.sufficient survives

    necessary : ¬ (μη² ≡ 1π' 24) → M.Separate
    necessary p = snd (M.necessary p)

    order-eight : M.Separate → (x : E.Candidate) → isMono (R.OnSphere.With.candidate 0 x)
    order-eight = M.order-eight survives
