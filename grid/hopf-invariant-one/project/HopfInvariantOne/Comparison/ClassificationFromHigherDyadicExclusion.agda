{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Comparison.ClassificationFromHigherDyadicExclusion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; injSuc)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Target using (AllowedDimension; HopfInvariantOneStatement)
import HopfInvariantOne.Geometry.ClassificationPowerTail as Primary

HighPowerExclusion : Type₀
HighPowerExclusion = (k n : ℕ) (degree : 2 + n ≡ Primary.large-degree (suc k)) → HSpace (S₊∙ (suc n)) → Empty.⊥

module With (fifteen : HSpace (S₊∙ 15) → Empty.⊥) (excludes : HighPowerExclusion) where
  private
    finish : (n : ℕ) (h : HSpace (S₊∙ (suc n))) →
      AllowedDimension (suc n) ⊎ (Σ[ k ∈ ℕ ] (2 + n ≡ Primary.large-degree k)) → AllowedDimension (suc n)
    finish n h (inl answer) = answer
    finish n h (inr (zero , e)) = Empty.rec (fifteen
      (subst {x = suc n} {y = 15} (λ m → HSpace (S₊∙ m)) (injSuc e) h))
    finish n h (inr (suc k , e)) = Empty.rec (excludes k n e h)

  classification : HopfInvariantOneStatement
  classification zero h = PT.∣ inl refl ∣₁
  classification (suc n) h = finish n h (Primary.alternative (suc n) h)
