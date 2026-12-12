{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CupBinomial where

-- An integral pointwise binomial identity. Its three mixed terms
-- will disappear after looping the mod-three reduction.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; isSetℕ; module PlusBis)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Data.Unit using (tt)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open PlusBis

cube : coHomK 2 → coHomK 6
cube x = x ⌣ₖ (x ⌣ₖ x)
mixed : coHomK 2 → coHomK 2 → coHomK 6
mixed x y = (x +ₖ y) ⌣ₖ (x ⌣ₖ y)

private
  reorder : (n : ℕ) (a b c d : coHomK n) →
    (a +ₖ b) +ₖ (c +ₖ d) ≡ (a +ₖ c) +ₖ (b +ₖ d)
  reorder n a b c d = sym (assocₖ n a b (c +ₖ d)) ∙ cong (a +ₖ_)
    (assocₖ n b c d ∙ cong (_+ₖ d) (commₖ n b c) ∙ sym (assocₖ n c b d))
    ∙ assocₖ n a c (b +ₖ d)
  abstract
    exchange : (x y : coHomK 2) → x ⌣ₖ y ≡ y ⌣ₖ x
    exchange x y = gradedComm'-⌣ₖ 2 2 x y ∙ -ₖ'-gen-inl-left 2 2 tt (inl tt) _
      ∙ cong (λ p → subst coHomK p (y ⌣ₖ x)) (isSetℕ _ _ (+'-comm 2 2) refl)
      ∙ transportRefl _
    reassoc : (x y z : coHomK 2) → x ⌣ₖ (y ⌣ₖ z) ≡ (x ⌣ₖ y) ⌣ₖ z
    reassoc x y z = assoc-⌣ₖ 2 2 2 x y z
      ∙ cong (λ p → subst coHomK p ((x ⌣ₖ y) ⌣ₖ z)) (isSetℕ _ _ (sym (+'-assoc 2 2 2)) refl)
      ∙ transportRefl _
    swap : (x y z : coHomK 2) → x ⌣ₖ (y ⌣ₖ z) ≡ y ⌣ₖ (x ⌣ₖ z)
    swap x y z = reassoc x y z ∙ cong (_⌣ₖ z) (exchange x y) ∙ sym (reassoc y x z)

    square : (x y : coHomK 2) →
      (x +ₖ y) ⌣ₖ (x +ₖ y) ≡ ((x ⌣ₖ x) +ₖ (y ⌣ₖ y)) +ₖ ((x ⌣ₖ y) +ₖ (x ⌣ₖ y))
    square x y = rightDistr-⌣ₖ 2 2 x y (x +ₖ y)
      ∙ cong₂ _+ₖ_ (leftDistr-⌣ₖ 2 2 x x y) (leftDistr-⌣ₖ 2 2 y x y
        ∙ commₖ 4 _ _ ∙ cong ((y ⌣ₖ y) +ₖ_) (exchange y x))
      ∙ reorder 4 _ _ _ _

    cross : (x y : coHomK 2) → (x ⌣ₖ (y ⌣ₖ y)) +ₖ (y ⌣ₖ (x ⌣ₖ x)) ≡ mixed x y
    cross x y = commₖ 6 _ _ ∙ cong₂ _+ₖ_
      (swap y x x ∙ cong (x ⌣ₖ_) (exchange y x)) (swap x y y)
      ∙ sym (rightDistr-⌣ₖ 2 4 x y (x ⌣ₖ y))

    parts : (x y : coHomK 2) → (x +ₖ y) ⌣ₖ ((x ⌣ₖ x) +ₖ (y ⌣ₖ y))
      ≡ (cube x +ₖ cube y) +ₖ mixed x y
    parts x y = rightDistr-⌣ₖ 2 4 x y _
      ∙ cong₂ _+ₖ_ (leftDistr-⌣ₖ 2 4 x _ _) (leftDistr-⌣ₖ 2 4 y _ _ ∙ commₖ 6 _ _)
      ∙ reorder 6 _ _ _ _ ∙ cong ((cube x +ₖ cube y) +ₖ_) (cross x y)

abstract
  expand : (x y : coHomK 2) → cube (x +ₖ y)
    ≡ (cube x +ₖ cube y) +ₖ (mixed x y +ₖ (mixed x y +ₖ mixed x y))
  expand x y = cong ((x +ₖ y) ⌣ₖ_) (square x y)
    ∙ leftDistr-⌣ₖ 2 4 (x +ₖ y) _ _
    ∙ cong₂ _+ₖ_ (parts x y) (leftDistr-⌣ₖ 2 4 (x +ₖ y) (x ⌣ₖ y) (x ⌣ₖ y))
    ∙ sym (assocₖ 6 (cube x +ₖ cube y) (mixed x y) _)
