{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointwiseRotation where

-- The third and fifth comparison columns cancel jointly.
-- We retain the path so it can be used on nullhomotopies.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ; lUnitₖ; commₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive; Sq⁺-zero)
open import PointwiseAdemNormalForm using (adem)

open import PointwiseAdem

private
  abstract
    one-two : (x : E 52) → Sq⁺ 54 1 (Sq⁺ 52 2 x) ≡ Sq⁺ 52 3 x
    one-two = adem 52 1 2 tt

    two-three : (x : E 52) → Sq⁺ 55 2 (Sq⁺ 52 3 x) ≡ add 57 (Sq⁺ 53 4 (Sq⁺ 52 1 x)) (Sq⁺ 52 5 x)
    two-three = adem 52 2 3 tt

    four-five : (x : E 52) → Sq⁺ 57 4 (Sq⁺ 52 5 x) ≡ add 61 (Sq⁺ 54 7 (Sq⁺ 52 2 x)) (add 61 (Sq⁺ 53 8 (Sq⁺ 52 1 x)) (Sq⁺ 52 9 x))
    four-five = adem 52 4 5 tt

    first-two : (x : E 53) → Sq⁺ 55 1 (Sq⁺ 53 2 x) ≡ Sq⁺ 53 3 x
    first-two = adem 53 1 2 tt

    five-three : (x : E 53) → Sq⁺ 56 5 (Sq⁺ 53 3 x) ≡ 0ₖ 61
    five-three = adem 53 5 3 tt

    one-four : (x : E 51) → Sq⁺ 55 1 (Sq⁺ 51 4 x) ≡ Sq⁺ 51 5 x
    one-four = adem 51 1 4 tt

    five-five : (x : E 51) → Sq⁺ 56 5 (Sq⁺ 51 5 x) ≡ Sq⁺ 52 9 (Sq⁺ 51 1 x)
    five-five = adem 51 5 5 tt

  a : E 51 → E 52
  a = Sq⁺ 51 1

first : E 51 → E 54
first x = Sq⁺ 52 2 (a x)

second : E 51 → E 53 → E 55
second x y = add 55 (Sq⁺ 51 4 x) (Sq⁺ 53 2 y)

operation : E 54 → E 55 → E 61
operation u v = add 61 (Sq⁺ 57 4 (Sq⁺ 55 2 (Sq⁺ 54 1 u)))
  (add 61 (Sq⁺ 56 5 (Sq⁺ 55 1 v)) (Sq⁺ 54 7 u))

private
  abstract
    left : (x : E 51) → Sq⁺ 57 4 (Sq⁺ 55 2 (Sq⁺ 54 1 (first x))) ≡
      add 61 (Sq⁺ 54 7 (first x)) (Sq⁺ 52 9 (a x))
    left x = cong (Sq⁺ 57 4)
      (cong (Sq⁺ 55 2) (one-two (a x)) ∙ two-three (a x)
        ∙ cong (λ z → add 57 z (Sq⁺ 52 5 (a x)))
          (cong (Sq⁺ 53 4) (first-first x) ∙ Sq⁺-zero 53 4)
        ∙ lUnitₖ 57 (Sq⁺ 52 5 (a x)))
      ∙ four-five (a x) ∙ cong (add 61 (Sq⁺ 54 7 (first x)))
        (cong (λ z → add 61 z (Sq⁺ 52 9 (a x)))
          (cong (Sq⁺ 53 8) (first-first x) ∙ Sq⁺-zero 53 8)
          ∙ lUnitₖ 61 (Sq⁺ 52 9 (a x)))

    right : (x : E 51) (y : E 53) → Sq⁺ 56 5 (Sq⁺ 55 1 (second x y)) ≡ Sq⁺ 52 9 (a x)
    right x y = cong (Sq⁺ 56 5) (Sq⁺-additive 55 1 (Sq⁺ 51 4 x) (Sq⁺ 53 2 y)
        ∙ cong₂ (add 56) (one-four x) (first-two y))
      ∙ Sq⁺-additive 56 5 (Sq⁺ 51 5 x) (Sq⁺ 53 3 y)
      ∙ cong₂ (add 61) (five-five x) (five-three y)
      ∙ rUnitₖ 61 (Sq⁺ 52 9 (a x))

abstract
  joint : (x : E 51) (y : E 53) →
    Sq⁺ 56 5 (Sq⁺ 55 1 (second x y)) ≡ Sq⁺ 52 9 (Sq⁺ 51 1 x)
  joint = right

  cancel : (x : E 51) (y : E 53) → operation (first x) (second x y) ≡ 0ₖ 61
  cancel x y = cong₂ (add 61) (left x)
      (cong (λ z → add 61 z (Sq⁺ 54 7 (first x))) (right x y)
        ∙ commₖ 61 (Sq⁺ 52 9 (a x)) (Sq⁺ 54 7 (first x)))
    ∙ +ₖ≡id-ℤ/2 61 (add 61 (Sq⁺ 54 7 (first x)) (Sq⁺ 52 9 (a x)))
