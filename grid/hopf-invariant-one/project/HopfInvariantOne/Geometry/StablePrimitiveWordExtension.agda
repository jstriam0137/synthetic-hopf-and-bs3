{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StablePrimitiveWordExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelPath'; isPropΠ; isSetΠ)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-zero; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; _<_; splitℕ-≤; ≤SumLeft; ≤SumRight; ≤-trans; suc-≤-suc)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Bool using (true; false)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import HopfInvariantOne.Geometry.SteenrodExpressionEvaluation using (module DegreeTransport)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.SphereFundamentalCross as Top
import HopfInvariantOne.Geometry.EMModTwoEndomorphisms as End
import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as Stable
import HopfInvariantOne.Geometry.SphereAugmentationPrimitive as Primitive
import HopfInvariantOne.Algebra.BinaryBasisHomEquality as Equality
import HopfInvariantOne.Serre.ConnectedLifting as CL

module Window (k q : ℕ) (inside : q < 2 + k) where
  n = 2 + k
  t = n + q
  K = EM∙ ℤ/2 n
  private
    module I = Sphere.Initial (suc k) using (fundamental)
    module P = Primitive.On I.fundamental (k + q)
    module F₂ = AbGroupStr (ℤ/2 .snd)
    below : (l : ℕ) → l < n → (x : coHomRed l ℤ/2 K) → x ≡ 0ₕ∙ l
    below l small = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM l) (funExt
      (Iso.inv (CL.Sections.evaluation-iso K (suc l) (connected-type-≤ (2 + l) (suc n) (suc-≤-suc small) (isConnectedEM {G' = ℤ/2} n))
        (λ x → f .fst x ≡ pt (EM∙ ℤ/2 l)) (λ x → isOfHLevelPath' (suc l) (hLevelEM ℤ/2 l) _ _)) (f .snd))))
    bottom : (x : coHomRed n ℤ/2 K) → coHomFun∙ n I.fundamental x ≡ 0ₕ∙ n → x ≡ 0ₕ∙ n
    bottom = ST.elim (λ _ → isSetΠ λ _ → isProp→isSet (ST.squash₂ _ _)) λ f → classify f (End.classify n f)
      where
      classify : ∀ f → (Σ[ b ∈ Cubical.Data.Bool.Bool ] End.branch K b ≡ f) →
        coHomFun∙ n I.fundamental ST.∣ f ∣₂ ≡ 0ₕ∙ n → ST.∣ f ∣₂ ≡ 0ₕ∙ n
      classify f (false , e) _ = cong ST.∣_∣₂ (sym e)
      classify f (true , e) vanishes = Empty.rec (Top.Top.nonzero n
        (cong ST.∣_∣₂ (sym (∘∙-idʳ I.fundamental)) ∙ cong (coHomFun∙ n I.fundamental) (cong ST.∣_∣₂ e) ∙ vanishes))

  module From (v : AbGroupHom (coHomRedGr t ℤ/2 K) ℤ/2) where
    module S (j : ℕ) (small : suc j < n) = Stable.At (suc k) (suc j) small using (Word; word; reduced; reduced-word)
    module At (l i : ℕ) (p : l + suc i ≡ t) where
      functional : AbGroupHom (coHomRedGr l ℤ/2 K) ℤ/2
      functional = compGroupHom (SqRed⁺Hom l (suc i)) (compGroupHom (DegreeTransport.degree-hom {X = K} p) v)
    KillsWords = (j i : ℕ) (small : suc j < n) (p : (n + suc j) + suc i ≡ t) (w : S.Word j small) →
      At.functional (n + suc j) i p .fst (S.word j small w) ≡ F₂.0g
    module Given (zero-word : KillsWords) where
      private
        positive : (j i : ℕ) (p : (n + suc j) + suc i ≡ t) →
          (x : coHomRed (n + suc j) ℤ/2 K) → At.functional (n + suc j) i p .fst x ≡ F₂.0g
        positive j i p = Equality.At.agree _ _ ℤ/2 (S.reduced j small) (S.word j small) (S.reduced-word j small)
          (At.functional (n + suc j) i p) trivGroupHom (zero-word j i small p)
          where
          b : n + suc j ≤ t
          b = subst (n + suc j ≤_) p ≤SumLeft
          small : suc j < n
          small = ≤-trans (suc-≤-suc (Cubical.Data.Nat.Order.≤-+-cancelˡ {k = n} {n = q} b)) inside
        at : (l i : ℕ) (p : l + suc i ≡ t) (x : P.AugmentationIdeal l) → At.functional l i p .fst (x .fst) ≡ F₂.0g
        at l i p x with splitℕ-≤ n l
        ... | inr low = cong (At.functional l i p .fst) (below l low (x .fst)) ∙ IsGroupHom.pres1 (At.functional l i p .snd)
        ... | inl (j , eq) = subst (λ l → (r : l + suc i ≡ t) (y : P.AugmentationIdeal l) →
          At.functional l i r .fst (y .fst) ≡ F₂.0g) (+-comm n j ∙ eq) (step j) p x
          where
          step : (j : ℕ) (r : (n + j) + suc i ≡ t) (y : P.AugmentationIdeal (n + j)) →
            At.functional (n + j) i r .fst (y .fst) ≡ F₂.0g
          step zero = subst (λ l → (r : l + suc i ≡ t) (y : P.AugmentationIdeal l) → At.functional l i r .fst (y .fst) ≡ F₂.0g) (sym (+-zero n))
            (λ r y → cong (At.functional n i r .fst) (bottom (y .fst) (y .snd)) ∙ IsGroupHom.pres1 (At.functional n i r .snd))
          step (suc t) r y = positive t i r (y .fst)
      form : P.Forms .fst
      form .fst = v
      form .snd = funExt λ { (d , i , p , x) → at (suc d) i (cong suc p) x }
