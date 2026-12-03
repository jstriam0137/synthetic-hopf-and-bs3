{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ProjectiveCupDegrees where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _∸_; +-comm; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc; pred-≤-pred; ≤-∸-+-cancel)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
open PlusBis

module At (d : ℕ) where
  Labels = F.Fin (suc d)
  p : Labels → ℕ
  p = F.toℕ
  q : Labels → ℕ
  q i = d ∸ p i
  degree : (i : Labels) → p i +' q i ≡ d
  degree i = +'≡+ (p i) (q i) ∙ +-comm (p i) (q i) ∙ ≤-∸-+-cancel (pred-≤-pred (FP.toℕ<n i))
  at : (k : ℕ) → k ≤ d → Labels
  at k le = FP.fromℕ' (suc d) k (suc-≤-suc le)
  located : (k : ℕ) (le : k ≤ d) → p (at k le) ≡ k
  located k le = FP.toFromId' (suc d) k (suc-≤-suc le)
  distinct : (k : ℕ) (le : k ≤ d) (i : Labels) → (at k le ≡ i → ⊥) → (k ≡ p i → ⊥)
  distinct k le i no e = no (FP.inj-toℕ (located k le ∙ e))
