{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaSuspensionMarks where

-- Compare the two correcting terms with the marked second and third stems.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import LowProducts using (η; η²; η·η; module ηη; module η²η)
open import StableStems.Range using (module Stem)
open import StableSecond using (second-stem; second-stem-at-one)
open import IndexedSuspension using (pack; raise; same)

-- These are the same sequences of iterated suspensions. Recursion
-- keeps their comparison linear in the number of suspensions.
opaque
  square : (k : ℕ) →
    pack (5 + k) (3 + k) (η² k) ≡ pack (suc (k + 4)) (suc (k + 2)) (Stem.suspend 2 (η² 0) k)
  square zero = refl
  square (suc k) = cong raise (square k)

  left : (k : ℕ) → pack (k + 4) (suc (k + 2)) (ηη.left k) ≡
    pack (2 + (k + 2)) (2 + (k + 1)) (η (suc k))
  left zero = refl
  left (suc k) = cong raise (left k)

  right : (k : ℕ) → pack (suc (k + 4)) (k + 4) (ηη.right k) ≡
    pack (3 + (k + 2)) (3 + (k + 1)) (η (2 + k))
  right zero = refl
  right (suc k) = cong raise (right k)

  left² : (k : ℕ) → pack (k + 6) (suc (k + 3)) (η²η.left k) ≡
    pack (6 + k) (4 + k) (η² (suc k))
  left² zero = refl
  left² (suc k) = cong raise (left² k)

  right² : (k : ℕ) → pack (suc (k + 6)) (k + 6) (η²η.right k) ≡
    pack (5 + (k + 2)) (5 + (k + 1)) (η (4 + k))
  right² zero = refl
  right² (suc k) = cong raise (right² k)

opaque
  two : fst (fst (second-stem 17)) (1 , tt) ≡ ∣ η 18 ∘∙ η 19 ∣₂
  two = second-stem-at-one 17
    ∙ cong ∣_∣₂ (same 22 20 (η² 17) (Stem.suspend 2 (η² 0) 17) (square 17))
    ∙ sym (η·η 17)
    ∙ cong ∣_∣₂ (cong₂ _∘∙_ (same 21 20 (ηη.left 17) (η 18) (left 17))
      (same 22 21 (ηη.right 17) (η 19) (right 17)))

  three : η²η.at 14 ≡ ∣ η² 15 ∘∙ η 18 ∣₂
  three = cong ∣_∣₂ (cong₂ _∘∙_ (same 20 18 (η²η.left 14) (η² 15) (left² 14))
    (same 21 20 (η²η.right 14) (η 18) (right² 14)))


open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import LowProducts using (η²·η)
open import MuProduct using (module Right)

abstract
  high : fst (Right.by-η (S₊∙ 21) 19) (fst (fst (first 18)) (1 , tt))
       ≡ fst (fst (second-stem 17)) (1 , tt)
  high = cong (fst (Right.by-η (S₊∙ 21) 19)) (first-at-one 18) ∙ sym two

  low : fst (Right.by-η (S₊∙ 19) 18) (fst (fst (second-stem 15)) (1 , tt))
      ≡ pos 12 ℤ[ Stem.G 3 14 ]· fst (fst (third-stem 14)) (1 , tt)
  low = cong (fst (Right.by-η (S₊∙ 19) 18)) (second-stem-at-one 15)
    ∙ sym three ∙ η²·η 14 ∙ cong (pos 12 ℤ[ Stem.G 3 14 ]·_) (sym (third-stem-at-one 14))
