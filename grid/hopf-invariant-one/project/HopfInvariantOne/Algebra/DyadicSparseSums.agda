{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.DyadicSparseSums where

-- A sum of s distinct powers of two has exactly s binary ones.
-- A sum of arbitrary s powers has at most s. Equal squarefree sums
-- have the same support, with an explicit proof at each exponent.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; doubleℕ)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (true≢false; false≢true)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_; length; map)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (Discrete; yes; no; ¬_)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
import HopfInvariantOne.Algebra.BinarySubset as B
import HopfInvariantOne.Algebra.SquarefreeRectangles as M
import HopfInvariantOne.Algebra.MayBinaryWeight as W
import HopfInvariantOne.Algebra.LucasParity as Lucas
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)

power-count : (n : ℕ) → W.popcount (twoPower n) ≡ 1
power-count zero = refl
power-count (suc n) = W.popcount-doubled-sum (twoPower n) ∙ power-count n

set-bit : {b : ℕ} → F.Fin b → B.Mask b → B.Mask b
set-bit {suc b} F.zero (z , m) = true , m
set-bit {suc b} (F.suc i) (z , m) = z , set-bit i m

set-here : {b : ℕ} (i : F.Fin b) (m : B.Mask b) → M.lookup b (set-bit i m) i ≡ true
set-here {suc b} F.zero m = refl
set-here {suc b} (F.suc i) m = set-here i (m .snd)

set-away : {b : ℕ} (i j : F.Fin b) (m : B.Mask b) → ¬ (i ≡ j)
  → M.lookup b (set-bit i m) j ≡ M.lookup b m j
set-away {suc b} F.zero F.zero m ne = Empty.rec (ne refl)
set-away {suc b} F.zero (F.suc j) m ne = refl
set-away {suc b} (F.suc i) F.zero m ne = refl
set-away {suc b} (F.suc i) (F.suc j) m ne = set-away i j (m .snd) (λ e → ne (cong F.suc e))

private
  add-double : (z : Bool) (a c : ℕ) →
    Lucas.with-bit z (a + c) ≡ (a + a) + Lucas.with-bit z c
  add-double false a c = W.double-add a c ∙ cong (_+ doubleℕ c) (W.double-as-add a)
  add-double true a c = cong suc (add-double false a c) ∙ sym (Nat.+-suc (a + a) (doubleℕ c))

set-value : {b : ℕ} (i : F.Fin b) (m : B.Mask b) → M.lookup b m i ≡ false
  → B.bitValue (set-bit i m) ≡ twoPower (F.toℕ i) + B.bitValue m
set-value {suc b} F.zero (false , m) clear = refl
set-value {suc b} F.zero (true , m) clear = Empty.rec (true≢false clear)
set-value {suc b} (F.suc i) (z , m) clear = cong (Lucas.with-bit z) (set-value i m clear) ∙ add-double z (twoPower (F.toℕ i)) (B.bitValue m)

set-count : {b : ℕ} (i : F.Fin b) (m : B.Mask b) → M.lookup b m i ≡ false
  → B.numberTrue (set-bit i m) ≡ suc (B.numberTrue m)
set-count {suc b} F.zero (false , m) clear = refl
set-count {suc b} F.zero (true , m) clear = Empty.rec (true≢false clear)
set-count {suc b} (F.suc i) (false , m) clear = set-count i m clear
set-count {suc b} (F.suc i) (true , m) clear = cong suc (set-count i m clear)

module InWidth (b : ℕ) where
  mask : List (F.Fin b) → B.Mask b
  mask [] = B.emptyMask b
  mask (i ∷ xs) = set-bit i (mask xs)
  value : List (F.Fin b) → ℕ
  value [] = 0
  value (i ∷ xs) = twoPower (F.toℕ i) + value xs

  Fresh : List (F.Fin b) → Type₀
  Fresh [] = Unit
  Fresh (i ∷ xs) = (M.lookup b (mask xs) i ≡ false) × Fresh xs

  represents : (xs : List (F.Fin b)) → Fresh xs → B.bitValue (mask xs) ≡ value xs
  represents [] f = B.empty-value b
  represents (i ∷ xs) (clear , fresh) = set-value i (mask xs) clear ∙ cong (twoPower (F.toℕ i) +_) (represents xs fresh)

  size : (xs : List (F.Fin b)) → Fresh xs → B.numberTrue (mask xs) ≡ length xs
  size [] f = B.empty-count b
  size (i ∷ xs) (clear , fresh) = set-count i (mask xs) clear ∙ cong suc (size xs fresh)

  exact : (xs : List (F.Fin b)) → Fresh xs → W.popcount (value xs) ≡ length xs
  exact xs f = cong W.popcount (sym (represents xs f)) ∙ B.popcount-value (mask xs) ∙ size xs f

  at-most : (xs : List (F.Fin b)) → W.popcount (value xs) ≤ length xs
  at-most [] = ≤-refl
  at-most (i ∷ xs) = ≤-trans (W.popcount-subadditive (twoPower (F.toℕ i)) (value xs))
    (≤-+-≤ (≤-reflexive (power-count (F.toℕ i))) (at-most xs))

  equal-support : (xs ys : List (F.Fin b)) → Fresh xs → Fresh ys → value xs ≡ value ys → mask xs ≡ mask ys
  equal-support xs ys fx fy equality = B.bitValue-injective (mask xs) (mask ys) (represents xs fx ∙ equality ∙ sym (represents ys fy))

  shorter-impossible : (xs ys : List (F.Fin b)) → Fresh xs → length ys < length xs → value xs ≡ value ys → ⊥
  shorter-impossible xs ys f strictly equality = <-irrefl (≤-trans strictly
    (subst (_≤ length ys) (cong W.popcount (sym equality) ∙ exact xs f) (at-most ys)))
