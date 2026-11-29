{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.LoopMultiplication where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed.Base

private
  variable
    ℓ ℓ' : Level

-- No equality of universe levels is required for this transfer.
module _ (B : Pointed ℓ) (X : Pointed ℓ')
  (e∙ : X ≃∙ ((pt B ≡ pt B) , refl)) where

  private
    e = fst e∙
    to-loop = fst e
    from-loop = invEq e

  multiply : typ X → typ X → typ X
  multiply x y = from-loop (to-loop x ∙ to-loop y)

  preserves : (x y : typ X)
    → to-loop (multiply x y) ≡ to-loop x ∙ to-loop y
  preserves x y = secEq e _

  unit-left : (x : typ X) → multiply (pt X) x ≡ x
  unit-left x = cong from-loop
    (cong (_∙ to-loop x) (snd e∙) ∙ sym (lUnit (to-loop x)))
    ∙ retEq e x

  unit-right : (x : typ X) → multiply x (pt X) ≡ x
  unit-right x = cong from-loop
    (cong (to-loop x ∙_) (snd e∙) ∙ sym (rUnit (to-loop x)))
    ∙ retEq e x

  reciprocal : typ X → typ X
  reciprocal x = from-loop (sym (to-loop x))

  private
    identity-back : from-loop refl ≡ pt X
    identity-back = sym (cong from-loop (snd e∙)) ∙ retEq e (pt X)

  inverse-left : (x : typ X) → multiply (reciprocal x) x ≡ pt X
  inverse-left x = cong from-loop
    (cong (_∙ to-loop x) (secEq e _) ∙ lCancel (to-loop x))
    ∙ identity-back

  inverse-right : (x : typ X) → multiply x (reciprocal x) ≡ pt X
  inverse-right x = cong from-loop
    (cong (to-loop x ∙_) (secEq e _) ∙ rCancel (to-loop x))
    ∙ identity-back

  associator : (x y z : typ X)
    → multiply x (multiply y z) ≡ multiply (multiply x y) z
  associator x y z = cong from-loop
    (cong (to-loop x ∙_) (preserves y z)
      ∙ assoc (to-loop x) (to-loop y) (to-loop z)
      ∙ cong (_∙ to-loop z) (sym (preserves x y)))

  left-translation : (x : typ X) → typ X ≃ typ X
  left-translation x = compEquiv e
    (compEquiv (compPathlEquiv (to-loop x)) (invEquiv e))

  right-translation : (x : typ X) → typ X ≃ typ X
  right-translation x = compEquiv e
    (compEquiv (compPathrEquiv (to-loop x)) (invEquiv e))

  left-translation-map : (x : typ X)
    → fst (left-translation x) ≡ multiply x
  left-translation-map x = refl

  right-translation-map : (x : typ X)
    → fst (right-translation x) ≡ (λ y → multiply y x)
  right-translation-map x = refl
