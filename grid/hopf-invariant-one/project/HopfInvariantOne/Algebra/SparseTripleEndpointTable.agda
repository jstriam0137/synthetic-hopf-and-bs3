{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseTripleEndpointTable where

-- Uniform arithmetic table for the long odd edge and even starts
-- 1 and a≥2 at internal degree 3*2^j+1. The endpoint equation itself
-- forces a=2, j, or j+1, with the three exact unordered endpoint lists.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order hiding (eq; lt; gt)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.CubicFrobenius using () renaming (twoPower to P)
import HopfInvariantOne.Algebra.DyadicSmallSums as Two
import HopfInvariantOne.Algebra.DyadicTriples as Three
import HopfInvariantOne.Algebra.DyadicExponents as X

private
  fresh-four : (a b c d : ℕ) → ¬ (a ≡ b) → ¬ (a ≡ c) → ¬ (a ≡ d)
    → ¬ (b ≡ c) → ¬ (b ≡ d) → ¬ (c ≡ d) → X.Fresh (a ∷ b ∷ c ∷ d ∷ [])
  fresh-four a b c d ab ac ad bc bd cd = (ab , ac , ad , tt) , Two.fresh₃ b c d bc bd cd
  at-two : (q : ℕ) → q + ((q + q) + (4 + 4)) ≡ 8 + (q + (q + q))
  at-two q = solveℕ!
  at-j : (q : ℕ) → q + ((q + q) + (4 + q)) ≡ ((q + q) + (q + q)) + 4
  at-j q = solveℕ!
  at-next : (q : ℕ) → q + ((q + q) + (4 + (q + q))) ≡ 4 + (q + ((q + q) + (q + q)))
  at-next q = solveℕ!
  not-one : (a : ℕ) → 2 ≤ a → suc a ≡ 2 → ⊥
  not-one a bound same = <-irrefl {m = 1} (subst (2 ≤_) (N.injSuc same) bound)

module Construction (r : ℕ) where
  j = 5 + r
  data Row (s b c e : ℕ) : Type₀ where
    low : s ≡ 2 → Three.Permutation₃ b c e 3 j (suc j) → Row s b c e
    middle : s ≡ j → Three.Permutation₃ b c e 2 (suc j) (suc j) → Row s b c e
    high : s ≡ suc j → Three.Permutation₃ b c e 2 j (suc (suc j)) → Row s b c e
  private
    ≥4-not-three : (k : ℕ) → ¬ (4 + k ≡ 3)
    ≥4-not-three k eq = N.snotz (N.injSuc (N.injSuc (N.injSuc eq)))
    ≥3-not-two : (k : ℕ) → ¬ (3 + k ≡ 2)
    ≥3-not-two k eq = N.snotz (N.injSuc (N.injSuc eq))
    two-high-not-low : ¬ (j ≡ suc (suc j))
    two-high-not-low eq = N.znots (N.inj-+m {l = 0} {m = j} {n = 2} eq)
    reduced : (b c e : ℕ) → 2 ≤ b → 2 ≤ c → 2 ≤ e
      → Two.Compression b c e (suc (suc j)) 2 → Three.Permutation₃ b c e 2 (suc j) (suc j)
    reduced b c e pb pc pe (Two.merge₁₂ bc (inl (bhigh , etwo))) =
      Three.middle (N.injSuc bhigh) (inr (sym bc ∙ N.injSuc bhigh , etwo))
    reduced b c e pb pc pe (Two.merge₁₂ bc (inr (btwo , _))) = Empty.rec (not-one b pb btwo)
    reduced b c e pb pc pe (Two.merge₁₃ be (inl (bhigh , ctwo))) =
      Three.middle (N.injSuc bhigh) (inl (ctwo , sym be ∙ N.injSuc bhigh))
    reduced b c e pb pc pe (Two.merge₁₃ be (inr (btwo , _))) = Empty.rec (not-one b pb btwo)
    reduced b c e pb pc pe (Two.merge₂₃ ce (inl (_ , ctwo))) = Empty.rec (not-one c pc ctwo)
    reduced b c e pb pc pe (Two.merge₂₃ ce (inr (btwo , chigh))) =
      Three.first btwo (inl (N.injSuc chigh , sym ce ∙ N.injSuc chigh))

  classify : (s b c e : ℕ) → 2 ≤ b → 2 ≤ c → 2 ≤ e
    → P b + (P c + P e) ≡ P j + (P (suc j) + (4 + P s)) → Row s b c e
  classify s b c e pb pc pe equal with N.discreteℕ s 2 | N.discreteℕ s j | N.discreteℕ s (suc j)
  ... | yes s2 | _ | _ = low s2 (Three.same-three b c e 3 j (suc j)
    (Two.fresh₃ 3 j (suc j) (λ e → ≥4-not-three (suc r) (sym e)) (λ e → ≥4-not-three (suc (suc r)) (sym e)) (λ e → N.sucn≠n (sym e)))
    (equal ∙ cong (λ n → P j + (P (suc j) + (4 + P n))) s2 ∙ at-two (P j)))
  ... | no _ | yes sj | _ = middle sj (reduced b c e pb pc pe (Two.three-into-two b c e (suc (suc j)) 2
    (equal ∙ cong (λ n → P j + (P (suc j) + (4 + P n))) sj ∙ at-j (P j))))
  ... | no _ | no _ | yes snext = high snext (Three.same-three b c e 2 j (suc (suc j))
    (Two.fresh₃ 2 j (suc (suc j)) (λ h → ≥3-not-two (2 + r) (sym h)) (λ h → ≥3-not-two (4 + r) (sym h)) two-high-not-low)
    (equal ∙ cong (λ n → P j + (P (suc j) + (4 + P n))) snext ∙ at-next (P j)))
  ... | no n2 | no nj | no nx = Empty.rec (X.shorter-impossible (j ∷ suc j ∷ 2 ∷ s ∷ []) (b ∷ c ∷ e ∷ [])
    (fresh-four j (suc j) 2 s (λ h → N.sucn≠n (sym h)) (≥3-not-two (2 + r)) (λ h → nj (sym h))
     (≥3-not-two (3 + r)) (λ h → nx (sym h)) (λ h → n2 (sym h))) ≤-refl
    (cong (P j +_) (Two.triple-value (suc j) 2 s) ∙ sym equal ∙ sym (Two.triple-value b c e)))
