{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.AdmissibleCobarRowBudget where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.FinSet.Base using (card)
open import Cubical.Data.FinSet.Cardinality using (cardEquiv)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Serre.AdmissibleCobarDiagonalRows as Diagonal
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarCardinality as Normal

module At (k D d : ℕ) (inside : d ≤ suc D) where
  private module A = Diagonal.At k D d inside using (slots; module K; module R; positive)
  normalized-size : ℕ → ℕ → ℕ
  normalized-size q t = card (_ , Normal.At.finite A.slots A.K.weights (_≡ᵇ t) q)
  abstract
    positive : ∀ q t → suc q + t ≡ d → normalized-size q t ≡ 2 ^ card (A.R.Row (suc q))
    positive q t p = Normal.At.cardinality A.slots A.K.weights (_≡ᵇ t) q
      ∙ cong (2 ^_) (sym (cardEquiv (A.R.Row (suc q)) (Normal.At.indices A.slots A.K.weights (_≡ᵇ t) q)
        PT.∣ A.positive q t p ∣₁))
