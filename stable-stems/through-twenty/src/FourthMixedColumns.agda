{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourthMixedColumns where

-- The Cartan expression for P⁴ on five degree-two factors.
-- Cycling the factors lets us check only one line and one parity.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import CubeCupProduct using (K; cube; split6; swap; switch2; switch6; switch8; switch24)
open import StemSeven.CartanTerms using (negative)

product : K → K → K → K → K → coHomK 10
product a b c d e = a ⌣ₖ b ⌣ₖ c ⌣ₖ d ⌣ₖ e
four : K → K → K → K → coHomK 24
four a b c d = cube (a ⌣ₖ b ⌣ₖ c ⌣ₖ d)
row : K → K → K → K → K → coHomK 26
row a b c d e = a ⌣ₖ (four b c d e +ₖ four b c d e)
terms : K → K → K → K → K → coHomK 26
terms a b c d e = row a b c d e +ₖ (row b c d e a +ₖ (row c d e a b +ₖ
  (row d e a b c +ₖ row e a b c d)))

abstract
  cycle : (a b c d e : K) → product a b c d e ≡ product b c d e a
  cycle a b c d e = swap 5 a b (c ⌣ₖ d ⌣ₖ e) ∙ cong (b ⌣ₖ_)
    (swap 3 a c (d ⌣ₖ e) ∙ cong (c ⌣ₖ_) (swap 1 a d e ∙ cong (d ⌣ₖ_) (switch2 a e)))

  cycle-four : (a b c d : K) → four a b c d ≡ four b c d a
  cycle-four a b c d = cong cube (swap 3 a b (c ⌣ₖ d)
    ∙ cong (b ⌣ₖ_) (swap 1 a c d ∙ cong (c ⌣ₖ_) (switch2 a d)))

  rotate : (A B C D E : coHomK 26) →
    A +ₖ (B +ₖ (C +ₖ (D +ₖ E))) ≡ B +ₖ (C +ₖ (D +ₖ (E +ₖ A)))
  rotate A B C D E = commₖ 26 A (B +ₖ (C +ₖ (D +ₖ E)))
    ∙ sym (assocₖ 26 B (C +ₖ (D +ₖ E)) A)
    ∙ cong (B +ₖ_) (sym (assocₖ 26 C (D +ₖ E) A) ∙ cong (C +ₖ_) (sym (assocₖ 26 D E A)))

  cycle-terms : (a b c d e : K) → terms a b c d e ≡ terms b c d e a
  cycle-terms a b c d e = rotate (row a b c d e) (row b c d e a)
    (row c d e a b) (row d e a b c) (row e a b c d)

  factor : (a b c d : K) → four a b c d ≡ cube a ⌣ₖ cube (b ⌣ₖ c ⌣ₖ d)
  factor a b c d = split6 a (b ⌣ₖ c ⌣ₖ d)

  sign : (a b c d : K) → four (-ₖ a) b c d ≡ -ₖ four a b c d
  sign a b c d = factor (-ₖ a) b c d ∙ cong (_⌣ₖ cube (b ⌣ₖ c ⌣ₖ d)) (negative a)
    ∙ sym (-Distₗ 6 18 (cube a) (cube (b ⌣ₖ c ⌣ₖ d))) ∙ cong (-ₖ_ {n = 24}) (sym (factor a b c d))

private
  branch : K → coHomK 24 → coHomK 26
  branch a u = a ⌣ₖ (u +ₖ u)

  abstract
    right : (a : K) {u v : coHomK 24} → u ≡ -ₖ v → branch a u ≡ -ₖ branch a v
    right a {u} {v} p = cong (a ⌣ₖ_) (cong₂ _+ₖ_ p p ∙ sym (-distrₖ 24 v v))
      ∙ sym (-Distᵣ 2 24 a (v +ₖ v))

    zero : (a : K) {u : coHomK 24} → u ≡ 0ₖ 24 → branch a u ≡ 0ₖ 26
    zero a p = cong (a ⌣ₖ_) (cong₂ _+ₖ_ p p ∙ rUnitₖ 24 _) ∙ ⌣ₖ-0ₖ 2 24 a

    sum : {u v w z : coHomK 26} → u ≡ -ₖ w → v ≡ -ₖ z → u +ₖ v ≡ -ₖ (w +ₖ z)
    sum {u} {v} {w} {z} p q = cong₂ _+ₖ_ p q ∙ sym (-distrₖ 26 w z)

    add-zero : {u v : coHomK 26} → u ≡ 0ₖ 26 → v ≡ 0ₖ 26 → u +ₖ v ≡ 0ₖ 26
    add-zero p q = cong₂ _+ₖ_ p q ∙ rUnitₖ 26 _

  last : (a b c d : K) → four b c d a ≡ four a b c d
  last a b c d = sym (cycle-four a b c d)
  third : (a b c d : K) → four c d a b ≡ four a b c d
  third a b c d = cycle-four c d a b ∙ cycle-four d a b c
  second : (a b c d : K) → four d a b c ≡ four a b c d
  second a b c d = cycle-four d a b c

  change : {u v w z : coHomK 24} → u ≡ v → v ≡ -ₖ w → z ≡ w → u ≡ -ₖ z
  change p r q = p ∙ r ∙ cong (-ₖ_ {n = 24}) (sym q)

abstract
  negate : (a b c d e : K) → terms (-ₖ a) b c d e ≡ -ₖ terms a b c d e
  negate a b c d e = sum (sym (-Distₗ 2 24 a (four b c d e +ₖ four b c d e))) (sum
    (right b (change (last (-ₖ a) c d e) (sign a c d e) (last a c d e))) (sum
    (right c (change (third (-ₖ a) b d e) (sign a b d e) (third a b d e))) (sum
    (right d (change (second (-ₖ a) b c e) (sign a b c e) (second a b c e)))
    (right e (sign a b c d)))))

  line : (a b c d e : K) → cube a ≡ 0ₖ 6 → terms a b c d e ≡ row a b c d e
  line a b c d e p = cong (row a b c d e +ₖ_)
    (add-zero (zero b (last a c d e ∙ kill c d e)) (add-zero
      (zero c (third a b d e ∙ kill b d e)) (add-zero
      (zero d (second a b c e ∙ kill b c e)) (zero e (kill b c d))))) ∙ rUnitₖ 26 (row a b c d e)
    where
    kill : (x y z : K) → four a x y z ≡ 0ₖ 24
    kill x y z = factor a x y z ∙ cong (_⌣ₖ cube (x ⌣ₖ y ⌣ₖ z)) p ∙ 0ₖ-⌣ₖ 6 18 (cube (x ⌣ₖ y ⌣ₖ z))
