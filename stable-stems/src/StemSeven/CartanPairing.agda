{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CartanPairing where

-- The cube is multiplicative in the degree-two inputs.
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
open import StemSeven.CupBinomial using (cube)
open import StemSeven.CartanTerms using (commute22)
import StemSeven.JamesAdemCube as J

abstract
  commute24 : (x : coHomK 2) (y : coHomK 4) → x ⌣ₖ y ≡ y ⌣ₖ x
  commute24 x y = gradedComm'-⌣ₖ 2 4 x y ∙ -ₖ'-gen-inl-left 2 4 tt (inl tt) _
    ∙ cong (λ p → subst coHomK p (y ⌣ₖ x)) (isSetℕ _ _ (+'-comm 2 4) refl)
    ∙ transportRefl _

  r224 : (x : coHomK 2) (y : coHomK 2) (z : coHomK 4) →
    x ⌣ₖ (y ⌣ₖ z) ≡ (x ⌣ₖ y) ⌣ₖ z
  r224 x y z = assoc-⌣ₖ 2 2 4 x y z
    ∙ cong (λ p → subst coHomK p ((x ⌣ₖ y) ⌣ₖ z)) (isSetℕ _ _ (sym (+'-assoc 2 2 4)) refl)
    ∙ transportRefl _

  r222 : (x : coHomK 2) (y : coHomK 2) (z : coHomK 2) →
    x ⌣ₖ (y ⌣ₖ z) ≡ (x ⌣ₖ y) ⌣ₖ z
  r222 x y z = assoc-⌣ₖ 2 2 2 x y z
    ∙ cong (λ p → subst coHomK p ((x ⌣ₖ y) ⌣ₖ z)) (isSetℕ _ _ (sym (+'-assoc 2 2 2)) refl)
    ∙ transportRefl _

  r228 : (x : coHomK 2) (y : coHomK 2) (z : coHomK 8) →
    x ⌣ₖ (y ⌣ₖ z) ≡ (x ⌣ₖ y) ⌣ₖ z
  r228 x y z = assoc-⌣ₖ 2 2 8 x y z
    ∙ cong (λ p → subst coHomK p ((x ⌣ₖ y) ⌣ₖ z)) (isSetℕ _ _ (sym (+'-assoc 2 2 8)) refl)
    ∙ transportRefl _

  r244 : (x : coHomK 2) (y : coHomK 4) (z : coHomK 4) →
    x ⌣ₖ (y ⌣ₖ z) ≡ (x ⌣ₖ y) ⌣ₖ z
  r244 x y z = assoc-⌣ₖ 2 4 4 x y z
    ∙ cong (λ p → subst coHomK p ((x ⌣ₖ y) ⌣ₖ z)) (isSetℕ _ _ (sym (+'-assoc 2 4 4)) refl)
    ∙ transportRefl _

  r246 : (x : coHomK 2) (y : coHomK 4) (z : coHomK 6) →
    x ⌣ₖ (y ⌣ₖ z) ≡ (x ⌣ₖ y) ⌣ₖ z
  r246 x y z = assoc-⌣ₖ 2 4 6 x y z
    ∙ cong (λ p → subst coHomK p ((x ⌣ₖ y) ⌣ₖ z)) (isSetℕ _ _ (sym (+'-assoc 2 4 6)) refl)
    ∙ transportRefl _

  r424 : (x : coHomK 4) (y : coHomK 2) (z : coHomK 4) →
    x ⌣ₖ (y ⌣ₖ z) ≡ (x ⌣ₖ y) ⌣ₖ z
  r424 x y z = assoc-⌣ₖ 4 2 4 x y z
    ∙ cong (λ p → subst coHomK p ((x ⌣ₖ y) ⌣ₖ z)) (isSetℕ _ _ (sym (+'-assoc 4 2 4)) refl)
    ∙ transportRefl _

  x2 : (a b : coHomK 2) (u v : coHomK 2) →
    (a ⌣ₖ b) ⌣ₖ (u ⌣ₖ v) ≡ (a ⌣ₖ u) ⌣ₖ (b ⌣ₖ v)
  x2 a b u v = sym (r224 a b (u ⌣ₖ v))
    ∙ cong (a ⌣ₖ_) (r222 b u v ∙ cong (_⌣ₖ v) (commute22 b u)
      ∙ sym (r222 u b v))
    ∙ r224 a u (b ⌣ₖ v)

  x4 : (a b : coHomK 2) (u v : coHomK 4) →
    (a ⌣ₖ b) ⌣ₖ (u ⌣ₖ v) ≡ (a ⌣ₖ u) ⌣ₖ (b ⌣ₖ v)
  x4 a b u v = sym (r228 a b (u ⌣ₖ v))
    ∙ cong (a ⌣ₖ_) (r244 b u v ∙ cong (_⌣ₖ v) (commute24 b u)
      ∙ sym (r424 u b v))
    ∙ r246 a u (b ⌣ₖ v)

  product : (x y : coHomK 2) → J.cube (x ⌣ₖ y) ≡ cube x ⌣ₖ cube y
  product x y = cong ((x ⌣ₖ y) ⌣ₖ_) (x2 x y x y) ∙ x4 x y (x ⌣ₖ x) (y ⌣ₖ y)
