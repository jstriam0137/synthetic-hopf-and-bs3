{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesAdemSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open import StemSeven.JamesAdemPair using (u)

private
  S = S₊ 4
  sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ 8
  sq north = refl
  sq south = refl
  sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 4} {m = 4})
    (cong u (merid a)) (cong u (merid a))
    ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
    ∙ (λ t j → ⌣ₖ-0ₖ 4 4 (u (merid a j)) t)) k i

  commute : (x y : coHomK 4) → x ⌣ₖ y ≡ y ⌣ₖ x
  commute x y = gradedComm'-⌣ₖ 4 4 x y ∙ -ₖ'-gen-inl-left 4 4 tt (inl tt) _
    ∙ cong (λ p → subst coHomK p (y ⌣ₖ x)) (isSetℕ _ _ (PlusBis.+'-comm 4 4) refl)
    ∙ transportRefl _

pair-square : (a b : S) →
  (u a +ₖ u b) ⌣ₖ (u a +ₖ u b) ≡ (u a ⌣ₖ u b) +ₖ (u a ⌣ₖ u b)
pair-square a b = rightDistr-⌣ₖ 4 4 x y (x +ₖ y) ∙ cong₂ _+ₖ_
  (leftDistr-⌣ₖ 4 4 x x y ∙ cong (_+ₖ (x ⌣ₖ y)) (sq a) ∙ lUnitₖ 8 _)
  (leftDistr-⌣ₖ 4 4 y x y ∙ cong₂ _+ₖ_ (commute y x) (sq b) ∙ rUnitₖ 8 _)
  where
  x = u a
  y = u b
