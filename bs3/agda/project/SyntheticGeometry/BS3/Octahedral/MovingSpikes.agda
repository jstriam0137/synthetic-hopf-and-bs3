{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.MovingSpikes where

-- The literal cone cocycle, natural under an ordinary path of finite
-- presentations.  It retains the selected chamber and full 2-loop.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.BoundaryCochains as BC
import SyntheticGeometry.Cellular.CirclePairing as CP

private
  variable ℓ ℓY : Level

SphereCode : Type ℓY → Type ℓY
SphereCode Y = Σ[ y ∈ Y ] Path (y ≡ y) refl refl

spike : (F : P.Presentation ℓ) → (P.Presentation.Triangle F → Bool)
  → {Y : Type ℓY} → SphereCode Y → P.Realization F → Y
spike F select {Y = Y} (y , u) = BC.Normal.cocycle (P.boundary-map F) fst (Y , y)
  (λ { (t , theta) → CP.wave (if select t then u else refl) theta })

spike-change : {F G : P.Presentation ℓ} (p : F ≡ G)
  (select : P.Presentation.Triangle G → Bool) {Y : Type ℓY} (c : SphereCode Y)
  → spike G select c ∘ pathToEquiv (cong P.Realization p) .fst
    ≡ spike F (select ∘ transport (cong P.Presentation.Triangle p)) c
spike-change {F = F} p select c = J
  (λ G p → (select : P.Presentation.Triangle G → Bool)
    → spike G select c ∘ pathToEquiv (cong P.Realization p) .fst
      ≡ spike F (select ∘ transport (cong P.Presentation.Triangle p)) c)
  (λ select → funExt (λ x → cong (spike F select c) (transportRefl x))
    ∙ cong (λ s → spike F s c) (sym (funExt (λ t → cong select (transportRefl t))))) p select
