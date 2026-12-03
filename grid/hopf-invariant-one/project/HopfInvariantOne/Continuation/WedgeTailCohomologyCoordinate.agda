{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.WedgeTailCohomologyCoordinate where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inr; push)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.StaircaseLayerCohomologySum as Wedge
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

module At {ℓ : Level} {P Q A B : Pointed ℓ} (e : P ≃∙ (A ⋁∙ₗ B)) (t : Q ≃∙ B) (m : Q →∙ P)
  (at : (x : typ Q) → ≃∙map e .fst (m .fst x) ≡ inr (≃∙map t .fst x)) (R : AbGroup ℓ) (d : ℕ) where
  private
    module H = Exact.Functor R d
    r = ≃∙map (invEquiv∙ e)
    s = ≃∙map (invEquiv∙ t)
    inc : B →∙ (A ⋁∙ₗ B)
    inc = inr , sym (push tt)
    back : (x : typ B) → r .fst (inr x) ≡ m .fst (s .fst x)
    back x = sym (cong (r .fst) (at (s .fst x) ∙ cong (inc .fst) (λ i → ≃∙→ret/sec∙ t .snd i .fst x)))
      ∙ (λ i → ≃∙→ret/sec∙ e .fst i .fst (m .fst (s .fst x)))
    binary : (z : coHomRed d R (A ⋁∙ₗ B)) → Wedge.Binary.read R d A B .fst .fst z .snd ≡ coHomFun∙ d inc z
    binary = ST.elim (λ _ → ST.isSetPathImplicit) λ u → refl
  abstract
    reads : (z : coHomRed d R P) → Wedge.Binary.read R d A B .fst .fst (coHomFun∙ d r z) .snd ≡ coHomFun∙ d s (coHomFun∙ d m z)
    reads z = binary (coHomFun∙ d r z) ∙ H.compose inc r z ∙ H.homotopy (r ∘∙ inc) (m ∘∙ s) back z ∙ sym (H.compose s m z)
