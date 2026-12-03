{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SingleExternalCupAxis where

-- A fixed homotopy degree with a single surviving product factor.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (second-in-isEquiv-comp→isEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (lift-map; lift-map-comp)
import HopfInvariantOne.Geometry.FiniteExternalCupHomotopy as H
import HopfInvariantOne.Geometry.FiniteLoopProductCoordinates as Co
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as C
open H using (Πₖ; action)

module At {n : ℕ} (X : F.Fin n → Pointed₀) (hom : (i : F.Fin n) → isHomogeneous (X i)) (k : ℕ) (j : F.Fin n)
  (others : (i : F.Fin n) → (j ≡ i → ⊥) → isContr (Πₖ k (X i))) where
  module D = H.Domain X k
  enter = action k (C.axis X j)

  private
    read-enter : (a : Πₖ k (X j)) → D.read (enter a) j ≡ a
    read-enter = ST.elim (λ _ → ST.isSetPathImplicit) λ a → cong ST.∣_∣₂ (Co.H.on X hom k j a)

    right : (x : Πₖ k (C.Product.P X)) → enter (D.read x j) ≡ x
    right x = isoFunInjective (equivToIso D.coordinates) _ _ (funExt component)
      where
      component : (i : F.Fin n) → D.read (enter (D.read x j)) i ≡ D.read x i
      component i with FP.discreteFin j i
      ... | yes eq = subst (λ l → D.read (enter (D.read x j)) l ≡ D.read x l) eq (read-enter (D.read x j))
      ... | no neq = isContr→isProp (others i neq) _ _

  axis-equiv : isEquiv enter
  axis-equiv = isoToIsEquiv (iso enter (λ x → D.read x j) right read-enter)

  detects : {Y : Pointed₀} (f : C.Product.P X →∙ Y) (column : X j →∙ Y) → f ∘∙ C.axis X j ≡ column
    → isEquiv (action k column) → isEquiv (action k f)
  detects f column result e = second-in-isEquiv-comp→isEquiv enter (action k f) (action k column) axis-equiv e
    (funExt (ST.elim (λ _ → ST.isSetPathImplicit) λ a → cong (λ h → ST.∣ h .fst a ∣₂)
      (cong (lift-map k) (sym result) ∙ lift-map-comp k f (C.axis X j))))
