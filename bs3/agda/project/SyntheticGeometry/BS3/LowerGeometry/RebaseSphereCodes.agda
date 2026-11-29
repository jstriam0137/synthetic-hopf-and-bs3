{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.LowerGeometry.RebaseSphereCodes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as T

rebase-code : {ℓ ℓ' : Level} {X : Type ℓ} (x₀ : X) → isConnected 2 X
  → (P : (Σ[ x ∈ X ] Path (x ≡ x) refl refl) → Type ℓ')
  → ((c : Σ[ x ∈ X ] Path (x ≡ x) refl refl) → isProp (P c))
  → ((u : Path (x₀ ≡ x₀) refl refl) → P (x₀ , u))
  → (c : Σ[ x ∈ X ] Path (x ≡ x) refl refl) → P c
rebase-code {X = X} x₀ connected P prop anchor (x , u) = T.rec (prop (x , u))
  (λ q → J (λ (x : X) _ → (u : Path (x ≡ x) refl refl) → P (x , u)) anchor q u)
  (isConnectedPath 1 connected x₀ x .fst)
