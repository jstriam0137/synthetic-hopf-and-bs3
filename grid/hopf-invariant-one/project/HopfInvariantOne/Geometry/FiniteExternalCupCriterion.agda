{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteExternalCupCriterion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-comm; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.Ring.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (lift-map)
import HopfInvariantOne.Geometry.FiniteExternalCupAdditivity as Add
import HopfInvariantOne.Geometry.FiniteCupWhitehead as W
open PlusBis

module At (Y : Type₀) (R : Ring ℓ-zero) (d n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → p i +' q i ≡ d)
  (basis : (i : F.Fin n) → Y → EM (Ring→AbGroup R) (q i)) where
  module A = Add.At Y R d n p q degree basis
  private
    enough : (i : F.Fin n) → q i + (2 + p i) ≡ 2 + d
    enough i = +-suc (q i) (suc (p i)) ∙ cong suc (+-suc (q i) (p i))
      ∙ cong (2 +_) (+-comm (q i) (p i) ∙ sym (+'≡+ (p i) (q i)) ∙ degree i)

  recognizes : ((k : ℕ) → k ≤ d → isEquiv (ST.map (lift-map k A.Cmp.Φ .fst))) → isEquiv (A.Cmp.Φ .fst)
  recognizes = W.criterion d A.Cmp.Φ (isOfHLevelΠ (2 + d) λ i →
    subst (λ h → isOfHLevel h (EM A.G (p i))) (enough i) (isOfHLevelPlus (q i) (hLevelEM A.G (p i))))
    (isOfHLevelΠ (2 + d) λ _ → hLevelEM A.G d) A.source A.origin A.target A.additive
