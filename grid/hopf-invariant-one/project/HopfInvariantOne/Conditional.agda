{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Conditional where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring.Base
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_; injSuc)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Target
open import HopfInvariantOne.Algebra.Wang

private
  variable
    ℓ : Level

-- OPEN GEOMETRIC OBLIGATION: Hopf/Thom construction, nonzero top square,
-- and the primary Adem obstruction, for the ACTUAL library H-space type.
record PrimaryReduction : Type where
  field
    primary : (n : ℕ) → HSpace (S₊∙ n)
      → PT.∥ (n ≡ 0) ⊎ (Σ[ j ∈ ℕ ] (suc n ≡ 2 ^ j)) ∥₁

-- OPEN GEOMETRIC OBLIGATION: identify the secondary differential and prove
-- that a sphere H-space supplies an actual lift detecting the correct h_j.
record HopfDetection (R : Ring ℓ) (W : WangInput R) : Type ℓ where
  open RingStr (snd R)
  open WangInput W
  field
    detect : (n j : ℕ) → HSpace (S₊∙ n) → suc n ≡ 2 ^ j
      → δ (h j) ≡ 0r

module Assembly (R : Ring ℓ) (W : WangInput R)
  (P : PrimaryReduction) (D : HopfDetection R W) where

  open PrimaryReduction P
  open HopfDetection D
  open Consequences R W

  -- This theorem has three explicit uninstantiated inputs W, P and D.
  -- It must never be reported as the unconditional Hopf invariant one theorem.
  conditional-HopfInvariantOne : HopfInvariantOneStatement
  conditional-HopfInvariantOne n hs =
    PT.rec (isPropAllowedDimension n) reduce (primary n hs)
    where
    power-case : (j : ℕ) → suc n ≡ 2 ^ j → AllowedDimension n
    power-case zero p = PT.∣ inl (injSuc p) ∣₁
    power-case (suc zero) p = PT.∣ inr (inl (injSuc p)) ∣₁
    power-case (suc (suc zero)) p = PT.∣ inr (inr (inl (injSuc p))) ∣₁
    power-case (suc (suc (suc zero))) p = PT.∣ inr (inr (inr (injSuc p))) ∣₁
    power-case (suc (suc (suc (suc k)))) p =
      Empty.rec (nonvanishing k (detect n (suc (suc (suc (suc k)))) hs p))

    reduce : (n ≡ 0) ⊎ (Σ[ j ∈ ℕ ] (suc n ≡ 2 ^ j)) → AllowedDimension n
    reduce (inl p) = PT.∣ inl p ∣₁
    reduce (inr (j , p)) = power-case j p
