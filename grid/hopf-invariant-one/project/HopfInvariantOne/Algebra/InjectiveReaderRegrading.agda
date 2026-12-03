{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.InjectiveReaderRegrading where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInjective)

module Source (G : ℕ → AbGroup ℓ-zero) (T : AbGroup ℓ-zero) where
  Moves : ℕ → Type₀
  Moves d = AbGroupHom (G d) T
  injective : {i j : ℕ} (p : i ≡ j) (ρ : Moves i) → isInjective ρ → isInjective (subst Moves p ρ)
  injective {i} p ρ inj = J (λ j p → isInjective (subst Moves p ρ)) (subst isInjective (sym (substRefl {B = Moves} ρ)) inj) p
