{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangMinimalMayWords where

-- At internal degree 1 + 2^(j+1), the weight-three third line
-- has only the edge triple representing h₀ hⱼ², up to permutation.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.CubicFrobenius using () renaming (twoPower to P)
import HopfInvariantOne.Algebra.BinaryEdgeDegrees as Edge
import HopfInvariantOne.Algebra.DyadicSmallSums as D
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.SparseEdgeResidues as R

word : R.Triple W.Cell → W.Word 3
word (x , y , z) = x , y , z , tt

standard : (j : ℕ) → R.Triple W.Cell
standard j = (0 , 0) , (0 , j) , (0 , j)

degree : ℕ → ℕ
degree j = 1 + P (suc j)

private
  short : ℕ → W.Cell
  short t = 0 , t

  short-total : (a b c : ℕ) → S.sumWord 3 S.internalCost (word (short a , short b , short c))
    ≡ P a + (P b + P c)
  short-total a b c = cong₂ _+_ (Edge.power-edge a)
    (cong₂ _+_ (Edge.power-edge b) (N.+-zero _ ∙ Edge.power-edge c))

  costs : (a b c : ℕ) → suc (a + a) · 1 + (suc (b + b) · 1 + (suc (c + c) · 1 + 0))
    ≡ 3 + ((a + (b + c)) + (a + (b + c)))
  costs a b c = solveℕ!

  minimum : (a b c : ℕ) → 3 + ((a + (b + c)) + (a + (b + c))) ≡ 3
    → (a ≡ 0) × (b ≡ 0) × (c ≡ 0)
  minimum a b c h = sides .fst , N.m+n≡0→m≡0×n≡0 (sides .snd)
    where
    total = N.m+n≡0→m≡0×n≡0 (N.injSuc (N.injSuc (N.injSuc h))) .fst
    sides = N.m+n≡0→m≡0×n≡0 total

  place : (a b c j : ℕ) → P a + (P b + P c) ≡ degree j
    → Σ[ o ∈ R.Order ] (short a , short b , short c) ≡ R.order o (standard j)
  place a b c j h with D.three-into-two a b c 0 (suc j) h
  ... | D.merge₁₂ ab (inl (bad , _)) = Empty.rec (N.snotz bad)
  ... | D.merge₁₂ ab (inr (aj , cz)) = R.bca , λ i → short (N.injSuc aj i) , short ((sym ab ∙ N.injSuc aj) i) , short (cz i)
  ... | D.merge₁₃ ac (inl (bad , _)) = Empty.rec (N.snotz bad)
  ... | D.merge₁₃ ac (inr (aj , bz)) = R.bac , λ i → short (N.injSuc aj i) , short (bz i) , short ((sym ac ∙ N.injSuc aj) i)
  ... | D.merge₂₃ bc (inl (az , bj)) = R.abc , λ i → short (az i) , short (N.injSuc bj i) , short ((sym bc ∙ N.injSuc bj) i)
  ... | D.merge₂₃ bc (inr (_ , bad)) = Empty.rec (N.snotz bad)

standard-degree : (j : ℕ) → S.sumWord 3 S.internalCost (word (standard j)) ≡ degree j
standard-degree j = short-total 0 j j

classify : (j : ℕ) (s : R.Triple W.Cell) → S.sumWord 3 S.internalCost (word s) ≡ degree j
  → S.sumWord 3 S.mayCost (word s) ≡ 3
  → Σ[ o ∈ R.Order ] s ≡ R.order o (standard j)
classify j ((a , x) , (b , y) , (c , z)) h w = result .fst , reduce ∙ result .snd
  where
  rows = minimum a b c (sym (costs a b c) ∙ w)
  reduce : ((a , x) , (b , y) , (c , z)) ≡ (short x , short y , short z)
  reduce i = (rows .fst i , x) , (rows .snd .fst i , y) , (rows .snd .snd i , z)
  result = place x y z j (sym (short-total x y z) ∙ sym (cong (λ v → S.sumWord 3 S.internalCost (word v)) reduce) ∙ h)
