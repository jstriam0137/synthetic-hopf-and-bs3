{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointwiseNinth where

-- Realize the degree-64 relation on the degree-51 variable
-- before any set truncation is taken.
open import Cubical.Foundations.Prelude
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ; lUnitₖ; assocₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive; Sq⁺-zero)

open import PointwiseAdem

private
  x₁ : E 51 → E 52
  x₁ = Sq⁺ 51 1
  x₂₁ : E 51 → E 54
  x₂₁ x = Sq⁺ 52 2 (x₁ x)

  abstract
    combine : (u v w : E 64) → add 64 (add 64 u v) (add 64 w (add 64 w v)) ≡ u
    combine u v w = cong (add 64 (add 64 u v))
      (assocₖ 64 w w v ∙ cong (λ z → add 64 z v) (+ₖ≡id-ℤ/2 64 w) ∙ lUnitₖ 64 v)
      ∙ sym (assocₖ 64 u v v) ∙ cong (add 64 u) (+ₖ≡id-ℤ/2 64 v) ∙ rUnitₖ 64 u

    first : (x : E 51) → Sq⁺ 60 4 (Sq⁺ 59 1 (Sq⁺ 51 8 x)) ≡
      add 64 (Sq⁺ 53 11 (Sq⁺ 51 2 x)) (Sq⁺ 52 12 (x₁ x))
    first x = cong (Sq⁺ 60 4) (first-eight x) ∙ four-nine x

    middle : (x : E 51) → Sq⁺ 60 4 (Sq⁺ 54 6 (x₂₁ x)) ≡ Sq⁺ 54 10 (x₂₁ x)
    middle x = four-six (x₂₁ x)
      ∙ cong (λ z → add 64 z (Sq⁺ 54 10 (x₂₁ x)))
        (cong (Sq⁺ 56 8) (two-two (x₁ x) ∙ cong (Sq⁺ 53 3) (first-first x)
          ∙ Sq⁺-zero 53 3) ∙ Sq⁺-zero 56 8)
      ∙ lUnitₖ 64 (Sq⁺ 54 10 (x₂₁ x))

    last : (x : E 51) → Sq⁺ 60 4 (Sq⁺ 52 8 (x₁ x)) ≡
      add 64 (Sq⁺ 54 10 (x₂₁ x)) (Sq⁺ 52 12 (x₁ x))
    last x = four-eight (x₁ x) ∙ cong (add 64 (Sq⁺ 54 10 (x₂₁ x)))
      (cong (λ z → add 64 z (Sq⁺ 52 12 (x₁ x)))
        (cong (Sq⁺ 53 11) (first-first x) ∙ Sq⁺-zero 53 11)
        ∙ lUnitₖ 64 (Sq⁺ 52 12 (x₁ x)))

N : E 51 → E 60
N x = add 60 (Sq⁺ 59 1 (Sq⁺ 51 8 x)) (add 60 (Sq⁺ 54 6 (x₂₁ x)) (Sq⁺ 52 8 (x₁ x)))
Q : E 51 → E 63
Q x = Sq⁺ 53 10 (Sq⁺ 51 2 x)

abstract
  fourth : (x : E 51) → Sq⁺ 60 4 (N x) ≡ Sq⁺ 63 1 (Q x)
  fourth x = Sq⁺-additive 60 4 (Sq⁺ 59 1 (Sq⁺ 51 8 x))
      (add 60 (Sq⁺ 54 6 (x₂₁ x)) (Sq⁺ 52 8 (x₁ x)))
    ∙ cong₂ (add 64) (first x)
      (Sq⁺-additive 60 4 (Sq⁺ 54 6 (x₂₁ x)) (Sq⁺ 52 8 (x₁ x))
        ∙ cong₂ (add 64) (middle x) (last x))
    ∙ combine (Sq⁺ 53 11 (Sq⁺ 51 2 x)) (Sq⁺ 52 12 (x₁ x)) (Sq⁺ 54 10 (x₂₁ x))
    ∙ sym (first-ten (Sq⁺ 51 2 x))

  triple : (x : E 51) → Sq⁺ 55 3 (Sq⁺ 52 3 (Sq⁺ 51 1 x)) ≡ 0ₖ 58
  triple x = three-three (x₁ x) ∙ cong (Sq⁺ 53 5) (first-first x) ∙ Sq⁺-zero 53 5
