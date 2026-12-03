{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.DyadicTriples where

-- A three-term dyadic decomposition of a three-bit number is the
-- same triple of exponents up to permutation. The proof also applies
-- when the left exponents are not known distinct in advance.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.CubicFrobenius using () renaming (twoPower to P)
import HopfInvariantOne.Algebra.DyadicSmallSums as S
import HopfInvariantOne.Algebra.DyadicExponents as X

data Permutation₃ (a b c x y z : ℕ) : Type₀ where
  first : a ≡ x → S.Permutation₂ b c y z → Permutation₃ a b c x y z
  middle : a ≡ y → S.Permutation₂ b c x z → Permutation₃ a b c x y z
  last : a ≡ z → S.Permutation₂ b c x y → Permutation₃ a b c x y z

private
  swap₁₂ : (a b c : ℕ) → a + (b + c) ≡ b + (a + c)
  swap₁₂ a b c = solveℕ!
  swap₁₃ : (a b c : ℕ) → a + (b + c) ≡ c + (a + b)
  swap₁₃ a b c = solveℕ!

same-three : (a b c x y z : ℕ) → X.Fresh (x ∷ y ∷ z ∷ [])
  → P a + (P b + P c) ≡ P x + (P y + P z) → Permutation₃ a b c x y z
same-three a b c x y z fresh equal with N.discreteℕ a b | N.discreteℕ a c | N.discreteℕ b c
... | yes ab | _ | _ = Empty.rec (X.shorter-impossible (x ∷ y ∷ z ∷ []) (suc a ∷ c ∷ []) fresh ≤-refl
    (S.triple-value x y z ∙ sym equal ∙ N.+-assoc (P a) (P b) (P c) ∙ cong (λ i → (P a + P i) + P c) (sym ab) ∙ sym (S.double-value (suc a) c)))
... | no _ | yes ac | _ = Empty.rec (X.shorter-impossible (x ∷ y ∷ z ∷ []) (suc a ∷ b ∷ []) fresh ≤-refl
    (S.triple-value x y z ∙ sym equal ∙ cong (P a +_) (N.+-comm (P b) (P c)) ∙ N.+-assoc (P a) (P c) (P b)
       ∙ cong (λ i → (P a + P i) + P b) (sym ac) ∙ sym (S.double-value (suc a) b)))
... | no _ | no _ | yes bc = Empty.rec (X.shorter-impossible (x ∷ y ∷ z ∷ []) (a ∷ suc b ∷ []) fresh ≤-refl
    (S.triple-value x y z ∙ sym equal ∙ cong (λ i → P a + (P b + P i)) (sym bc) ∙ sym (S.double-value a (suc b))))
... | no ab | no ac | no bc with X.same-members (a ∷ b ∷ c ∷ []) (x ∷ y ∷ z ∷ []) (S.fresh₃ a b c ab ac bc) fresh
    (S.triple-value a b c ∙ equal ∙ sym (S.triple-value x y z)) a (inl refl)
... | inl ax = first ax (S.two-sums b c y z (N.inj-m+ {m = P x} (cong (_+ (P b + P c)) (cong P (sym ax)) ∙ equal)))
... | inr (inl ay) = middle ay (S.two-sums b c x z (N.inj-m+ {m = P y} (cong (_+ (P b + P c)) (cong P (sym ay)) ∙ equal ∙ swap₁₂ (P x) (P y) (P z))))
... | inr (inr (inl az)) = last az (S.two-sums b c x y (N.inj-m+ {m = P z} (cong (_+ (P b + P c)) (cong P (sym az)) ∙ equal ∙ swap₁₃ (P x) (P y) (P z))))
... | inr (inr (inr no-member)) = Empty.rec no-member
