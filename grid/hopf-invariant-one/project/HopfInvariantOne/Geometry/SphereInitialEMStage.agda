{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereInitialEMStage where

-- The initial stage over a positive-dimensional sphere is an actual
-- homotopy fiber of its fundamental EM coordinate.  Its layer-to-sphere
-- cohomology map is onto in every nonnegative degree, without an SC or
-- resolution-comparison hypothesis.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Unit using (isPropUnit*)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.HITs.Sn using (S₊∙; sphereElim)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (_⌣ₖ_; 0ₖ-⌣ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRed; coHomRedGr; coHomFun∙; 0ₕ∙; subst-EM-0ₖ; coHom≅coHomRed)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
  using (Hⁿ[Sᵐ,G]Full; HⁿSⁿ-raw≃G; gen-HⁿSⁿ-raw; HⁿSⁿ-raw≃G-inv; HⁿSⁿ-raw≃G-inv-isInv)
open import HopfInvariantOne.Geometry.FiniteEMTower
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Basic

open PlusBis

module Initial (n : ℕ) where
  N = suc n

  coordinates : EMCoordinates
  EMCoordinates.count coordinates = 1
  EMCoordinates.degree coordinates _ = N

  fundamental : S₊∙ N →∙ EM∙ ℤ/2 N
  fundamental = gen-HⁿSⁿ-raw ℤ/2Ring N

  observations : Observations (S₊∙ N) coordinates
  observations _ = fundamental

  module S = Stage observations
  module C = PointedArrow S.projection
  module E (d : ℕ) = Basic.Exact S.projection ℤ/2 d

  coordinate : EMProduct coordinates →∙ EM∙ ℤ/2 N
  coordinate = (λ x → x fzero) , refl

  scalar : ℤ/2 .fst → EM∙ ℤ/2 N →∙ EM∙ ℤ/2 N
  scalar a .fst x = subst (EM ℤ/2) (+'-comm N 0) (_⌣ₖ_ {G'' = ℤ/2Ring} {n = N} {m = 0} x a)
  scalar a .snd = cong (subst (EM ℤ/2) (+'-comm N 0)) (0ₖ-⌣ₖ {G'' = ℤ/2Ring} N 0 a)
    ∙ subst-EM-0ₖ (+'-comm N 0)

  private
    raw-equivalence = HⁿSⁿ-raw≃G ℤ/2 N

    scalar-reconstructs : (f : S₊∙ N →∙ EM∙ ℤ/2 N)
      → scalar (raw-equivalence .fst f) ∘∙ fundamental ≡ f
    scalar-reconstructs f =
      sym (retEq raw-equivalence (scalar (raw-equivalence .fst f) ∘∙ fundamental))
      ∙ cong (invEq raw-equivalence)
        (cong (raw-equivalence .fst)
          (→∙Homogeneous≡ (isHomogeneousEM N) refl)
          ∙ HⁿSⁿ-raw≃G-inv-isInv ℤ/2Ring N (raw-equivalence .fst f))
      ∙ retEq raw-equivalence f

    top-preimage : (f : S₊∙ N →∙ EM∙ ℤ/2 N) → C.Cofiber →∙ EM∙ ℤ/2 N
    top-preimage f = scalar (raw-equivalence .fst f) ∘∙ (coordinate ∘∙ S.layer-evaluation)

    top-preimage-computation : (f : S₊∙ N →∙ EM∙ ℤ/2 N)
      → top-preimage f ∘∙ C.quotient ≡ f
    top-preimage-computation f = →∙Homogeneous≡ (isHomogeneousEM N) refl
      ∙ scalar-reconstructs f

  top-surjective : isSurjective (E.quotient-pullback N)
  top-surjective = ST.elim (λ _ → isProp→isSet PT.squash₁)
    (λ f → PT.∣ ST.∣ top-preimage f ∣₂ , cong ST.∣_∣₂ (top-preimage-computation f) ∣₁)

  zero-degree : (x : coHomRed zero ℤ/2 (S₊∙ N)) → x ≡ 0ₕ∙ zero
  zero-degree = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM zero)
      (funExt (sphereElim n
        (λ x → isProp→isOfHLevelSuc n (AbGroupStr.is-set (ℤ/2 .snd) (f .fst x) (0ₖ {G = ℤ/2} 0)))
        (f .snd)))))

  other-degree : (d : ℕ) → ¬ (suc d ≡ N)
    → (x : coHomRed (suc d) ℤ/2 (S₊∙ N)) → x ≡ 0ₕ∙ (suc d)
  other-degree d unequal x = sym (retEq e x)
    ∙ cong (invEq e) (isPropUnit* (e .fst x) (e .fst (0ₕ∙ (suc d))))
    ∙ retEq e (0ₕ∙ (suc d))
    where
    e = compGroupEquiv (invGroupEquiv (coHom≅coHomRed d ℤ/2 (S₊∙ N)))
      (Hⁿ[Sᵐ,G]Full ℤ/2 (suc d) n .snd (snotz , unequal)) .fst

  layer-surjective : (d : ℕ) → isSurjective (E.quotient-pullback d)
  layer-surjective zero x = PT.∣ 0ₕ∙ zero ,
    IsGroupHom.pres1 (E.quotient-pullback zero .snd) ∙ sym (zero-degree x) ∣₁
  layer-surjective (suc d) with discreteℕ (suc d) N
  ... | yes equal = subst (λ k → isSurjective (E.quotient-pullback k)) (sym equal) top-surjective
  ... | no unequal = λ x → PT.∣ 0ₕ∙ (suc d) ,
    IsGroupHom.pres1 (E.quotient-pullback (suc d) .snd) ∙ sym (other-degree d unequal x) ∣₁

  restriction-zero : (d : ℕ) (x : coHomRed d ℤ/2 (S₊∙ N))
    → coHomFun∙ d S.projection x ≡ 0ₕ∙ d
  restriction-zero d = E.surjective-quotient-zero-restriction d (layer-surjective d)
