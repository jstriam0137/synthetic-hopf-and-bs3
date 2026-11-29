{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.TransportReflNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path

hold : ∀ {ℓ} {X : Type ℓ} → X → X
hold {X = X} = transport (refl {x = X})

natural : ∀ {ℓ} {X : Type ℓ} {x y : X} (p : x ≡ y)
  → cong hold p ∙ transportRefl y ≡ transportRefl x ∙ p
natural p = Square→compPath (λ t u → transportRefl (p t) u)
