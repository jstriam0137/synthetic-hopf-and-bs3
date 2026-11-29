{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.EquivalencePathReadback where

-- The canonical path inverse for an equivalence retains its complete
-- congruence reading.  This is used for the actual transverse sweep.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.GroupoidLaws

private
  variable ℓ : Level

readback : {A B : Type ℓ} (e : A ≃ B) (x y : A) (p : e .fst x ≡ e .fst y)
  → cong (e .fst) (isoFunInjective (equivToIso e) x y p) ≡ p
readback {B = B} = EquivJ
  (λ A e → (x y : A) (p : e .fst x ≡ e .fst y)
    → cong (e .fst) (isoFunInjective (equivToIso e) x y p) ≡ p)
  (λ x y p → doubleCompPath-elim refl p refl
    ∙ cong (_∙ refl) (sym (lUnit p)) ∙ sym (rUnit p))
