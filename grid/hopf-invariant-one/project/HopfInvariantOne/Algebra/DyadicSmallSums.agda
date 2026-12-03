{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.DyadicSmallSums where

-- Uniform classification of the possible one-carry endpoint equations:
-- two dyadic summands are unique up to permutation. Whenever three
-- powers sum to two, a repeated exponent in the three merges, leaving
-- exactly the two target exponents up to permutation.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order using (≤-refl; ≤-sucℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.DyadicExponents as X
open import HopfInvariantOne.Algebra.CubicFrobenius renaming (twoPower to P)

singleton-value : (i : ℕ) → X.value (i ∷ []) ≡ P i
singleton-value i = N.+-zero _
double-value : (i j : ℕ) → X.value (i ∷ j ∷ []) ≡ P i + P j
double-value i j = cong (P i +_) (singleton-value j)
triple-value : (i j k : ℕ) → X.value (i ∷ j ∷ k ∷ []) ≡ P i + (P j + P k)
triple-value i j k = cong (P i +_) (double-value j k)
fresh₂ : (i j : ℕ) → ¬ (i ≡ j) → X.Fresh (i ∷ j ∷ [])
fresh₂ i j neq = (neq , tt) , tt , tt
fresh₃ : (i j k : ℕ) → ¬ (i ≡ j) → ¬ (i ≡ k) → ¬ (j ≡ k) → X.Fresh (i ∷ j ∷ k ∷ [])
fresh₃ i j k ij ik jk = (ij , ik , tt) , fresh₂ j k jk

power-injective : (i j : ℕ) → P i ≡ P j → i ≡ j
power-injective i j same with X.same-members (i ∷ []) (j ∷ []) (tt , tt) (tt , tt)
  (singleton-value i ∙ same ∙ sym (singleton-value j)) i (inl refl)
... | inl p = p
... | inr abs = Empty.rec abs

Permutation₂ : (a b c d : ℕ) → Type₀
Permutation₂ a b c d = ((a ≡ c) × (b ≡ d)) ⊎ ((a ≡ d) × (b ≡ c))

private
  duplicate : (a b : ℕ) → a ≡ b → P a + P b ≡ P (suc a)
  duplicate a b same = cong (P a +_) (cong P (sym same))
  impossible-two-one : (a b c : ℕ) → ¬ (a ≡ b) → P a + P b ≡ P c → ⊥
  impossible-two-one a b c ne equal = X.shorter-impossible (a ∷ b ∷ []) (c ∷ []) (fresh₂ a b ne) ≤-refl
    (double-value a b ∙ equal ∙ sym (singleton-value c))

two-sums : (a b c d : ℕ) → P a + P b ≡ P c + P d → Permutation₂ a b c d
two-sums a b c d equal with N.discreteℕ a b | N.discreteℕ c d
... | yes ab | yes cd = inl (ac , sym ab ∙ ac ∙ cd)
  where ac = N.injSuc (power-injective (suc a) (suc c) (sym (duplicate a b ab) ∙ equal ∙ duplicate c d cd))
... | yes ab | no cd = Empty.rec (impossible-two-one c d (suc a) cd (sym equal ∙ duplicate a b ab))
... | no ab | yes cd = Empty.rec (impossible-two-one a b (suc c) ab (equal ∙ duplicate c d cd))
... | no ab | no cd with X.same-members (a ∷ b ∷ []) (c ∷ d ∷ []) (fresh₂ a b ab) (fresh₂ c d cd)
  (double-value a b ∙ equal ∙ sym (double-value c d)) a (inl refl)
... | inl ac = inl (ac , power-injective b d (N.inj-m+ {m = P c} (cong (_+ P b) (cong P (sym ac)) ∙ equal)))
... | inr (inl ad) = inr (ad , power-injective b c (N.inj-m+ {m = P d} (cong (_+ P b) (cong P (sym ad)) ∙ equal ∙ N.+-comm (P c) (P d))))
... | inr (inr abs) = Empty.rec abs

data Compression (a b c x y : ℕ) : Type₀ where
  merge₁₂ : a ≡ b → Permutation₂ (suc a) c x y → Compression a b c x y
  merge₁₃ : a ≡ c → Permutation₂ (suc a) b x y → Compression a b c x y
  merge₂₃ : b ≡ c → Permutation₂ a (suc b) x y → Compression a b c x y

three-into-two : (a b c x y : ℕ) → P a + (P b + P c) ≡ P x + P y → Compression a b c x y
three-into-two a b c x y equal with N.discreteℕ a b | N.discreteℕ a c | N.discreteℕ b c
... | yes ab | _ | _ = merge₁₂ ab (two-sums (suc a) c x y
  (cong (_+ P c) (sym (duplicate a b ab)) ∙ sym (N.+-assoc (P a) (P b) (P c)) ∙ equal))
... | no ab | yes ac | _ = merge₁₃ ac (two-sums (suc a) b x y
  (cong (_+ P b) (sym (duplicate a c ac)) ∙ sym (N.+-assoc (P a) (P c) (P b)) ∙ cong (P a +_) (N.+-comm (P c) (P b)) ∙ equal))
... | no ab | no ac | yes bc = merge₂₃ bc (two-sums a (suc b) x y (cong (P a +_) (sym (duplicate b c bc)) ∙ equal))
... | no ab | no ac | no bc = Empty.rec (X.shorter-impossible (a ∷ b ∷ c ∷ []) (x ∷ y ∷ []) (fresh₃ a b c ab ac bc) ≤-refl
  (triple-value a b c ∙ equal ∙ sym (double-value x y)))
