{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CubeCupProduct where

-- Commuting an even degree past the first cup factor.
-- The cube of a product is the product of the cubes.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ; module PlusBis)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Data.Unit using (tt)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open import StemSeven.CartanTerms using (commute22)
open PlusBis

K = coHomK 2
cube : {n : ℕ} → coHomK n → coHomK (n +' (n +' n))
cube x = x ⌣ₖ x ⌣ₖ x

abstract
  associate : (m n k : ℕ) {p : m +' (n +' k) ≡ (m +' n) +' k}
    (x : coHomK m) (y : coHomK n) (z : coHomK k) →
    x ⌣ₖ y ⌣ₖ z ≡ subst coHomK (sym p) ((x ⌣ₖ y) ⌣ₖ z)
  associate m n k {p} x y z = assoc-⌣ₖ m n k x y z
    ∙ cong (λ u → subst coHomK u ((x ⌣ₖ y) ⌣ₖ z)) (isSetℕ _ _ (sym (+'-assoc m n k)) (sym p))

  swap : (k : ℕ) (x y : K) (z : coHomK (suc k)) → x ⌣ₖ y ⌣ₖ z ≡ y ⌣ₖ x ⌣ₖ z
  swap k x y z = assoc-⌣ₖ 2 2 (suc k) x y z
    ∙ cong (λ u → subst coHomK (sym (+'-assoc 2 2 (suc k))) (u ⌣ₖ z)) (commute22 x y)
    ∙ sym (assoc-⌣ₖ 2 2 (suc k) y x z)

  switch24 : (x : K) (y : coHomK 24) → x ⌣ₖ y ≡ y ⌣ₖ x
  switch24 x y = gradedComm'-⌣ₖ 2 24 x y ∙ -ₖ'-gen-inl-left 2 24 tt (inl tt) _
    ∙ cong (λ p → subst coHomK p (y ⌣ₖ x)) (isSetℕ _ _ (+'-comm 24 2) refl)
    ∙ transportRefl _

  switch2 : (x : K) (y : coHomK 2) → x ⌣ₖ y ≡ y ⌣ₖ x
  switch2 x y = gradedComm'-⌣ₖ 2 2 x y ∙ -ₖ'-gen-inl-left 2 2 tt (inl tt) _
    ∙ cong (λ p → subst coHomK p (y ⌣ₖ x)) (isSetℕ _ _ (+'-comm 2 2) refl)
    ∙ transportRefl _

  pair2x2 : (x : K) (y : coHomK 2) (u : coHomK 2) (v : coHomK 2) →
    (x ⌣ₖ y) ⌣ₖ u ⌣ₖ v ≡ (x ⌣ₖ u) ⌣ₖ y ⌣ₖ v
  pair2x2 x y u v = sym (associate 2 2 4 {p = refl} x y (u ⌣ₖ v) ∙ transportRefl _)
    ∙ cong (x ⌣ₖ_) (associate 2 2 2 {p = refl} y u v ∙ transportRefl _
      ∙ cong (_⌣ₖ v) (gradedComm'-⌣ₖ 2 2 y u ∙ -ₖ'-gen-inl-left 2 2 tt (inl tt) _
        ∙ cong (λ p → subst coHomK p (u ⌣ₖ y)) (isSetℕ _ _ (+'-comm 2 2) refl) ∙ transportRefl _)
      ∙ sym (associate 2 2 2 {p = refl} u y v ∙ transportRefl _))
    ∙ associate 2 2 4 {p = refl} x u (y ⌣ₖ v) ∙ transportRefl _

  pair2x4 : (x : K) (y : coHomK 2) (u : coHomK 4) (v : coHomK 4) →
    (x ⌣ₖ y) ⌣ₖ u ⌣ₖ v ≡ (x ⌣ₖ u) ⌣ₖ y ⌣ₖ v
  pair2x4 x y u v = sym (associate 2 2 8 {p = refl} x y (u ⌣ₖ v) ∙ transportRefl _)
    ∙ cong (x ⌣ₖ_) (associate 2 4 4 {p = refl} y u v ∙ transportRefl _
      ∙ cong (_⌣ₖ v) (gradedComm'-⌣ₖ 2 4 y u ∙ -ₖ'-gen-inl-left 2 4 tt (inl tt) _
        ∙ cong (λ p → subst coHomK p (u ⌣ₖ y)) (isSetℕ _ _ (+'-comm 4 2) refl) ∙ transportRefl _)
      ∙ sym (associate 4 2 4 {p = refl} u y v ∙ transportRefl _))
    ∙ associate 2 4 6 {p = refl} x u (y ⌣ₖ v) ∙ transportRefl _

  split2 : (x : K) (y : coHomK 2) → cube (x ⌣ₖ y) ≡ cube x ⌣ₖ cube y
  split2 x y = cong ((x ⌣ₖ y) ⌣ₖ_) (pair2x2 x y x y)
    ∙ pair2x4 x y (x ⌣ₖ x) (y ⌣ₖ y)

  switch4 : (x : K) (y : coHomK 4) → x ⌣ₖ y ≡ y ⌣ₖ x
  switch4 x y = gradedComm'-⌣ₖ 2 4 x y ∙ -ₖ'-gen-inl-left 2 4 tt (inl tt) _
    ∙ cong (λ p → subst coHomK p (y ⌣ₖ x)) (isSetℕ _ _ (+'-comm 4 2) refl)
    ∙ transportRefl _

  pair4x2 : (x : K) (y : coHomK 4) (u : coHomK 2) (v : coHomK 4) →
    (x ⌣ₖ y) ⌣ₖ u ⌣ₖ v ≡ (x ⌣ₖ u) ⌣ₖ y ⌣ₖ v
  pair4x2 x y u v = sym (associate 2 4 6 {p = refl} x y (u ⌣ₖ v) ∙ transportRefl _)
    ∙ cong (x ⌣ₖ_) (associate 4 2 4 {p = refl} y u v ∙ transportRefl _
      ∙ cong (_⌣ₖ v) (gradedComm'-⌣ₖ 4 2 y u ∙ -ₖ'-gen-inl-left 4 2 tt (inl tt) _
        ∙ cong (λ p → subst coHomK p (u ⌣ₖ y)) (isSetℕ _ _ (+'-comm 2 4) refl) ∙ transportRefl _)
      ∙ sym (associate 2 4 4 {p = refl} u y v ∙ transportRefl _))
    ∙ associate 2 2 8 {p = refl} x u (y ⌣ₖ v) ∙ transportRefl _

  pair4x4 : (x : K) (y : coHomK 4) (u : coHomK 4) (v : coHomK 8) →
    (x ⌣ₖ y) ⌣ₖ u ⌣ₖ v ≡ (x ⌣ₖ u) ⌣ₖ y ⌣ₖ v
  pair4x4 x y u v = sym (associate 2 4 12 {p = refl} x y (u ⌣ₖ v) ∙ transportRefl _)
    ∙ cong (x ⌣ₖ_) (associate 4 4 8 {p = refl} y u v ∙ transportRefl _
      ∙ cong (_⌣ₖ v) (gradedComm'-⌣ₖ 4 4 y u ∙ -ₖ'-gen-inl-left 4 4 tt (inl tt) _
        ∙ cong (λ p → subst coHomK p (u ⌣ₖ y)) (isSetℕ _ _ (+'-comm 4 4) refl) ∙ transportRefl _)
      ∙ sym (associate 4 4 8 {p = refl} u y v ∙ transportRefl _))
    ∙ associate 2 4 12 {p = refl} x u (y ⌣ₖ v) ∙ transportRefl _

  split4 : (x : K) (y : coHomK 4) → cube (x ⌣ₖ y) ≡ cube x ⌣ₖ cube y
  split4 x y = cong ((x ⌣ₖ y) ⌣ₖ_) (pair4x2 x y x y)
    ∙ pair4x4 x y (x ⌣ₖ x) (y ⌣ₖ y)

  switch6 : (x : K) (y : coHomK 6) → x ⌣ₖ y ≡ y ⌣ₖ x
  switch6 x y = gradedComm'-⌣ₖ 2 6 x y ∙ -ₖ'-gen-inl-left 2 6 tt (inl tt) _
    ∙ cong (λ p → subst coHomK p (y ⌣ₖ x)) (isSetℕ _ _ (+'-comm 6 2) refl)
    ∙ transportRefl _

  pair6x2 : (x : K) (y : coHomK 6) (u : coHomK 2) (v : coHomK 6) →
    (x ⌣ₖ y) ⌣ₖ u ⌣ₖ v ≡ (x ⌣ₖ u) ⌣ₖ y ⌣ₖ v
  pair6x2 x y u v = sym (associate 2 6 8 {p = refl} x y (u ⌣ₖ v) ∙ transportRefl _)
    ∙ cong (x ⌣ₖ_) (associate 6 2 6 {p = refl} y u v ∙ transportRefl _
      ∙ cong (_⌣ₖ v) (gradedComm'-⌣ₖ 6 2 y u ∙ -ₖ'-gen-inl-left 6 2 tt (inl tt) _
        ∙ cong (λ p → subst coHomK p (u ⌣ₖ y)) (isSetℕ _ _ (+'-comm 2 6) refl) ∙ transportRefl _)
      ∙ sym (associate 2 6 6 {p = refl} u y v ∙ transportRefl _))
    ∙ associate 2 2 12 {p = refl} x u (y ⌣ₖ v) ∙ transportRefl _

  pair6x4 : (x : K) (y : coHomK 6) (u : coHomK 4) (v : coHomK 12) →
    (x ⌣ₖ y) ⌣ₖ u ⌣ₖ v ≡ (x ⌣ₖ u) ⌣ₖ y ⌣ₖ v
  pair6x4 x y u v = sym (associate 2 6 16 {p = refl} x y (u ⌣ₖ v) ∙ transportRefl _)
    ∙ cong (x ⌣ₖ_) (associate 6 4 12 {p = refl} y u v ∙ transportRefl _
      ∙ cong (_⌣ₖ v) (gradedComm'-⌣ₖ 6 4 y u ∙ -ₖ'-gen-inl-left 6 4 tt (inl tt) _
        ∙ cong (λ p → subst coHomK p (u ⌣ₖ y)) (isSetℕ _ _ (+'-comm 4 6) refl) ∙ transportRefl _)
      ∙ sym (associate 4 6 12 {p = refl} u y v ∙ transportRefl _))
    ∙ associate 2 4 18 {p = refl} x u (y ⌣ₖ v) ∙ transportRefl _

  split6 : (x : K) (y : coHomK 6) → cube (x ⌣ₖ y) ≡ cube x ⌣ₖ cube y
  split6 x y = cong ((x ⌣ₖ y) ⌣ₖ_) (pair6x2 x y x y)
    ∙ pair6x4 x y (x ⌣ₖ x) (y ⌣ₖ y)

  switch8 : (x : K) (y : coHomK 8) → x ⌣ₖ y ≡ y ⌣ₖ x
  switch8 x y = gradedComm'-⌣ₖ 2 8 x y ∙ -ₖ'-gen-inl-left 2 8 tt (inl tt) _
    ∙ cong (λ p → subst coHomK p (y ⌣ₖ x)) (isSetℕ _ _ (+'-comm 8 2) refl)
    ∙ transportRefl _

  pair8x2 : (x : K) (y : coHomK 8) (u : coHomK 2) (v : coHomK 8) →
    (x ⌣ₖ y) ⌣ₖ u ⌣ₖ v ≡ (x ⌣ₖ u) ⌣ₖ y ⌣ₖ v
  pair8x2 x y u v = sym (associate 2 8 10 {p = refl} x y (u ⌣ₖ v) ∙ transportRefl _)
    ∙ cong (x ⌣ₖ_) (associate 8 2 8 {p = refl} y u v ∙ transportRefl _
      ∙ cong (_⌣ₖ v) (gradedComm'-⌣ₖ 8 2 y u ∙ -ₖ'-gen-inl-left 8 2 tt (inl tt) _
        ∙ cong (λ p → subst coHomK p (u ⌣ₖ y)) (isSetℕ _ _ (+'-comm 2 8) refl) ∙ transportRefl _)
      ∙ sym (associate 2 8 8 {p = refl} u y v ∙ transportRefl _))
    ∙ associate 2 2 16 {p = refl} x u (y ⌣ₖ v) ∙ transportRefl _

  pair8x4 : (x : K) (y : coHomK 8) (u : coHomK 4) (v : coHomK 16) →
    (x ⌣ₖ y) ⌣ₖ u ⌣ₖ v ≡ (x ⌣ₖ u) ⌣ₖ y ⌣ₖ v
  pair8x4 x y u v = sym (associate 2 8 20 {p = refl} x y (u ⌣ₖ v) ∙ transportRefl _)
    ∙ cong (x ⌣ₖ_) (associate 8 4 16 {p = refl} y u v ∙ transportRefl _
      ∙ cong (_⌣ₖ v) (gradedComm'-⌣ₖ 8 4 y u ∙ -ₖ'-gen-inl-left 8 4 tt (inl tt) _
        ∙ cong (λ p → subst coHomK p (u ⌣ₖ y)) (isSetℕ _ _ (+'-comm 4 8) refl) ∙ transportRefl _)
      ∙ sym (associate 4 8 16 {p = refl} u y v ∙ transportRefl _))
    ∙ associate 2 4 24 {p = refl} x u (y ⌣ₖ v) ∙ transportRefl _

  split8 : (x : K) (y : coHomK 8) → cube (x ⌣ₖ y) ≡ cube x ⌣ₖ cube y
  split8 x y = cong ((x ⌣ₖ y) ⌣ₖ_) (pair8x2 x y x y)
    ∙ pair8x4 x y (x ⌣ₖ x) (y ⌣ₖ y)
