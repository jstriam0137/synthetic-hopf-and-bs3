{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FifthDerivative where

-- Restrict the first input to a square-zero class. In characteristic
-- three, the fourth and fifth powers have derivatives 1 and 2.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; isSetℕ; module PlusBis)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import StemSeven.CupBinomial using (cube; mixed; expand)
open import StemSeven.LoopCoefficient using (triple)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Data.Unit using (tt)
open PlusBis

four : coHomK 2 → coHomK 8
four x = x ⌣ₖ cube x
five : coHomK 2 → coHomK 10
five x = x ⌣ₖ four x

private
  abstract
    interchange : (x y : coHomK 2) (z : coHomK 6) →
      y ⌣ₖ (x ⌣ₖ z) ≡ x ⌣ₖ (y ⌣ₖ z)
    interchange x y z = assoc-⌣ₖ 2 2 6 y x z
      ∙ cong (λ u → subst coHomK (sym (+'-assoc 2 2 6)) (u ⌣ₖ z)) (sw y x)
      ∙ sym (assoc-⌣ₖ 2 2 6 x y z)
      where
      sw : (a b : coHomK 2) → a ⌣ₖ b ≡ b ⌣ₖ a
      sw a b = gradedComm'-⌣ₖ 2 2 a b ∙ -ₖ'-gen-inl-left 2 2 tt (inl tt) _
        ∙ cong (λ p → subst coHomK p (b ⌣ₖ a)) (isSetℕ _ _ (+'-comm 2 2) refl)
        ∙ transportRefl _

    repeated : (x : coHomK 2) (z : coHomK 6) → x ⌣ₖ x ≡ 0ₖ 4 →
      x ⌣ₖ (x ⌣ₖ z) ≡ 0ₖ 10
    repeated x z p = assoc-⌣ₖ 2 2 6 x x z
      ∙ cong (λ w → subst coHomK w ((x ⌣ₖ x) ⌣ₖ z)) (isSetℕ _ _ (sym (+'-assoc 2 2 6)) refl)
      ∙ transportRefl _ ∙ cong (_⌣ₖ z) p ∙ 0ₖ-⌣ₖ 4 6 z

    carry : (n : ℕ) (x : coHomK 2) (y z : coHomK n) →
      x ⌣ₖ (y +ₖ triple z) ≡ (x ⌣ₖ y) +ₖ triple (x ⌣ₖ z)
    carry n x y z = leftDistr-⌣ₖ 2 n x y (triple z)
      ∙ cong ((x ⌣ₖ y) +ₖ_) (leftDistr-⌣ₖ 2 n x z (z +ₖ z)
        ∙ cong ((x ⌣ₖ z) +ₖ_) (leftDistr-⌣ₖ 2 n x z z))

tail₄ : coHomK 2 → coHomK 2 → coHomK 8
tail₄ x y = (x +ₖ y) ⌣ₖ mixed x y

abstract
  fourth : (x y : coHomK 2) → x ⌣ₖ x ≡ 0ₖ 4 →
    four (x +ₖ y) ≡ ((x ⌣ₖ cube y) +ₖ four y) +ₖ triple (tail₄ x y)
  fourth x y p = cong ((x +ₖ y) ⌣ₖ_) (expand x y
    ∙ cong (_+ₖ triple (mixed x y)) (cong (_+ₖ cube y)
      (cong (x ⌣ₖ_) p ∙ ⌣ₖ-0ₖ 2 4 x) ∙ lUnitₖ 6 _))
    ∙ carry 6 _ _ _ ∙ cong (_+ₖ triple (tail₄ x y)) (rightDistr-⌣ₖ 2 6 x y (cube y))

  fifth : (x y : coHomK 2) → x ⌣ₖ x ≡ 0ₖ 4 →
    five (x +ₖ y) ≡ (((x ⌣ₖ four y) +ₖ (x ⌣ₖ four y)) +ₖ five y)
      +ₖ triple ((x +ₖ y) ⌣ₖ tail₄ x y)
  fifth x y p = cong ((x +ₖ y) ⌣ₖ_) (fourth x y p)
    ∙ carry 8 _ _ _ ∙ cong (_+ₖ triple ((x +ₖ y) ⌣ₖ tail₄ x y))
      (leftDistr-⌣ₖ 2 8 _ _ _
       ∙ cong₂ _+ₖ_ (rightDistr-⌣ₖ 2 8 x y _ ∙ cong₂ _+ₖ_ (repeated x (cube y) p)
          (interchange x y (cube y)) ∙ lUnitₖ 10 _)
         (rightDistr-⌣ₖ 2 8 x y (four y))
       ∙ assocₖ 10 _ _ _)

  four-zero : (x : coHomK 2) → x ⌣ₖ x ≡ 0ₖ 4 → four x ≡ 0ₖ 8
  four-zero x p = cong (x ⌣ₖ_) (cong (x ⌣ₖ_) p ∙ ⌣ₖ-0ₖ 2 4 x) ∙ ⌣ₖ-0ₖ 2 6 x

  five-zero : (x : coHomK 2) → x ⌣ₖ x ≡ 0ₖ 4 → five x ≡ 0ₖ 10
  five-zero x p = cong (x ⌣ₖ_) (four-zero x p) ∙ ⌣ₖ-0ₖ 2 8 x
