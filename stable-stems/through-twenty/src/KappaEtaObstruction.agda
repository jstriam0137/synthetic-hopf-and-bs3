{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaEtaObstruction where

-- The two η readings above d₀ separate the fourth and fifth
-- tower stages. The second η vanishes on X₄ but survives on X₅.
-- Thus the top cell sees an obstruction to lifting the extension.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)

private module ConeTopCoordinate where
  -- A lift dies after postcomposition with the stage projection.
  -- If the projection is injective on the bottom sphere, every
  -- extension must carry an obstruction in the top cell of the cone.
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
  import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
  import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
  open import AdamsStage using (Spots)
  open import SteenrodChains using (Profile; shift)
  import ObservationExact
  open IsGroupHom
  open ST using (∣_∣₂)

  module At (P : Profile) (n : ℕ) {X : Pointed₀} (o : Spots P (suc n) X)
    (a b : ℕ) (f : S₊∙ (2 + a) →∙ S₊∙ (suc b)) where
    module D = ObservationExact.At P (suc n) X o using (module A; module E; null)

    module C = PointedArrow f
    p = D.A.S.projection
    Y = D.A.Y

    module Given (v : S₊∙ (suc b) →∙ Y) (u : C.Cofiber →∙ X)
      (e : u ∘∙ C.quotient ≡ p ∘∙ v) where
      module L = Lift.Coordinates {L = D.E.coordinates} o u using (LiftData; merely-lift)
      Zero : D.E.Idx → Type
      Zero i = ∣ o i ∘∙ u ∣₂ ≡ 0ₕ∙ (suc (D.E.m i))
      private
        abstract
          away : (i : D.E.Idx) → ¬ (D.E.m i ≡ 2 + a) → Zero i
          away i h = T.rec (ST.squash₂ _ _) (λ { (z , d) → sym d ∙ cong (fst J.connecting)
            (Sphere.Initial.other-degree (suc a) (n + shift P (fst i)) h z)
            ∙ pres1 (snd J.connecting) }) (J.kernel-quotient-image-connecting ∣ o i ∘∙ u ∣₂
            (cong ∣_∣₂ (∘∙-assoc (o i) u C.quotient ∙ cong (o i ∘∙_) e
              ∙ sym (∘∙-assoc (o i) p v) ∙ cong (_∘∙ v) (D.null i)
              ∙ →∙Homogeneous≡ (isHomogeneousEM _) refl)))
            where module J = LES.Sequence f ℤ/2 (D.E.m i)

          cancel : isInjective (D.A.proj b) → L.LiftData → ∣ v ∘∙ f ∣₂ ≡ 1π' (2 + a)
          cancel mono (w , q) = cong (ST.map (_∘∙ f))
            (isInjective→isMono (D.A.proj b) mono {x = ∣ v ∣₂} {y = ∣ w ∘∙ C.quotient ∣₂}
              (cong ∣_∣₂ (sym e ∙ cong (_∘∙ C.quotient) (sym q) ∙ ∘∙-assoc p w C.quotient)))
            ∙ cong ∣_∣₂ (∘∙-assoc w C.quotient f)
            ∙ cong (fst (π'∘∙Hom (suc a) w)) (cong ∣_∣₂ C.quotient-null)
            ∙ pres1 (snd (π'∘∙Hom (suc a) w))

      abstract
        detects : (j : D.E.Idx) → ((i : D.E.Idx) → (i ≡ j) ⊎ (¬ (D.E.m i ≡ 2 + a))) →
          isInjective (D.A.proj b) → ¬ (∣ v ∘∙ f ∣₂ ≡ 1π' (2 + a)) → ¬ Zero j
        detects j single mono live h = T.rec Empty.isProp⊥ (λ q → live (cancel mono q)) (L.merely-lift all)
          where
          all : (i : D.E.Idx) → Zero i
          all i with single i
          ... | inl t = subst Zero (sym t) h
          ... | inr t = away i t

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import StableTower
open import StableProfiles using (P4)
open import FreeSteenrodLayer using (module Layer)
open import HopfWitnesses using (η₆₀; η₆₁; eta60; eta61)
open import NuStarNu using (ν₆₂)
import SixteenEtaInclusion

import StableTimeline
import SixteenSource
import EtaKappaAxis
import Toda
open ST using (∣_∣₂)

private
  module E = Layer P4 41 using (Idx; m)
  only : (i : E.Idx) → (i ≡ (5 , tt)) ⊎ (¬ (E.m i ≡ 62))
  only (0 , _) = inr (<→≢ (16 , refl))
  only (1 , _) = inr (<→≢ (9 , refl))
  only (2 , _) = inr (<→≢ (7 , refl))
  only (3 , _) = inr (<→≢ (2 , refl))
  only (4 , _) = inr (<→≢ (1 , refl))
  only (5 , tt) = inl refl
  only (6 , _) = inr (λ e → <→≢ (0 , refl) (sym e))
  only (7 , _) = inr (λ e → <→≢ (0 , refl) (sym e))
  only (8 , _) = inr (λ e → <→≢ (2 , refl) (sym e))
  only (9 , _) = inr (λ e → <→≢ (4 , refl) (sym e))
  only (10 , _) = inr (λ e → <→≢ (5 , refl) (sym e))
  only (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) , ())

  Kills : Pointed₀ → Type
  Kills X = (u : S₊∙ 60 →∙ X) → ∣ (u ∘∙ η₆₀) ∘∙ η₆₁ ∣₂ ≡ 1π' 62

  abstract
    lift-zero : {X Y : Pointed₀} (p : Y →∙ X) → isInjective (π'∘∙Hom 61 p) → Kills X → Kills Y
    lift-zero p mono h u = mono ∣ (u ∘∙ η₆₀) ∘∙ η₆₁ ∣₂
      (cong ∣_∣₂ (sym (∘∙-assoc p (u ∘∙ η₆₀) η₆₁)
        ∙ cong (_∘∙ η₆₁) (sym (∘∙-assoc p u η₆₀))) ∙ h (p ∘∙ u))

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (module B₀; module D₀; module B₁; module D₁; module B₂; module D₂; o₃; module B₃; module D₃;
     X₄; o₄; module B₄; module D₄; o₅; module B₅; module D₅; module C₆)
  module A = EtaKappaAxis.Over t η₆₀ η₆₁ eta60 eta61
  private
    module C = ConeTopCoordinate.At P4 40 o₄ 60 60 η₆₁
    module O = SixteenSource.Over t using (source; product)
    abstract
      mono₃ : isInjective (B₃.proj 61)
      mono₃ = T.rec (isPropIsInjective _) (λ { (v , nz) →
        D₃.injects 61 (D₃.Single.onto (7 , tt) tt ∣ v ∣₂ nz) }) O.product

      mono₅ : isInjective (B₅.proj 61)
      mono₅ = T.rec (isPropIsInjective _) (λ { (v , nz , _) →
        D₅.injects 61 (D₅.Single.onto (6 , tt) tt ∣ v ∣₂ nz) }) O.source

      zero : Kills X₄
      zero = lift-zero B₃.S.projection mono₃ (lift-zero B₂.S.projection (D₂.vacant 61 tt)
        (lift-zero B₁.S.projection (D₁.vacant 61 tt) (lift-zero B₀.S.projection (D₀.vacant 61 tt)
          SixteenEtaInclusion.vanishes)))

  module Given (s : A.Product) where
    u = fst s
    v = fst (snd s)
    g = B₄.S.projection ∘∙ v
    module J = Toda.Triple g η₆₁ ν₆₂
    private
      abstract
        live : ¬ (∣ v ∘∙ η₆₁ ∣₂ ≡ 1π' 62)
        live h = T.rec Empty.isProp⊥ (λ { (w , hit , e) →
          let r = C₆.Axis.r (5 , tt) in hit (cong (fst r) (mono₅ ∣ w ∣₂ (cong ∣_∣₂ e ∙ h))
            ∙ IsGroupHom.pres1 (snd r)) }) (A.B.lifts eta61 v (fst (snd (snd (snd s)))))

    abstract
      left : T.∥ J.Left ∥₁
      left = Iso.fun ST.PathIdTrunc₀Iso
        (cong (λ y → ∣ y ∘∙ η₆₁ ∣₂) (snd (snd (snd (snd s)))) ∙ zero u)

      obstruction : (l : J.Left) →
        ¬ (coHomFun∙ 63 (J.extension l) ∣ o₄ (5 , tt) ∣₂ ≡ 0ₕ∙ 63)
      obstruction l = C.Given.detects v (J.extension l) (C.C.specified-extension-codomain g l)
        (5 , tt) only (D₄.vacant 60 tt) live
