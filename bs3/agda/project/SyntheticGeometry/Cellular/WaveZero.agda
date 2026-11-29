{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.WaveZero where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.S1 as C
import Cubical.HITs.Pushout.Base as P
import SyntheticGeometry.Cellular.CirclePairing as CP
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.FlagTopCochains as FT
import SyntheticGeometry.Cellular.WaveCochains as WC

private
  variable ℓI ℓCell ℓQ ℓX : Level

wave-zero : {X : Pointed ℓX} (x : C.S¹) → CP.wave {Z = X} refl x ≡ refl
wave-zero C.base = refl
wave-zero (C.loop _) = refl

module Flags (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (charts : FT.Flags.RegionCharts I presentation Q) (X : Pointed ℓX) where
  module W = WC.Flags I presentation Q charts X
  raw-zero : W.raw (λ _ _ → refl) ≡ (λ _ → refl)
  raw-zero = funExt λ b → wave-zero (fst (snd (invEq (W.torus-chart charts) b)))
  cocycle-zero : (x : P.Pushout W.Boundary.source W.Boundary.target)
    → W.N.cocycle (λ _ → refl) x ≡ pt X
  cocycle-zero (P.inl _) = refl
  cocycle-zero (P.inr _) = refl
  cocycle-zero (P.push _ _) = refl
  realize-zero : W.realize (λ _ _ → refl) ≡ (λ _ → pt X)
  realize-zero = funExt λ x → cong (λ k → W.N.cocycle k (fst W.Boundary.total-chart x)) raw-zero
    ∙ cocycle-zero (fst W.Boundary.total-chart x)
