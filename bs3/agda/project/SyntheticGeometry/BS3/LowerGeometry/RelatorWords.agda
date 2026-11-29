{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.LowerGeometry.RelatorWords where

-- Shared literal index maps keep all class witnesses on the same words.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Unit using (Unit)
import SyntheticGeometry.BS3.FiniteExtensions.TwoGeneratorWord as W

sign : Unit → W.Word
sign _ = W.square W.first
binary : Unit → W.Word
binary _ = W.binary
axial : Bool → W.Word
axial true = W.axial-conjugate
axial false = W.axial-fourth

choose : ∀ {ℓ} {X : Type ℓ} → X → X → Bool → X
choose x y true = x
choose x y false = y
