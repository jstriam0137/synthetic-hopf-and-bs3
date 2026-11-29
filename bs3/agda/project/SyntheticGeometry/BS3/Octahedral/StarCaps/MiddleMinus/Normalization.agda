{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Octahedral.StarCaps.MiddleMinus.Normalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.HITs.Pushout.Base as Pushout
import SyntheticGeometry.Cellular.FlagPresentation as P
open import SyntheticGeometry.Cellular.FreeCells
open import SyntheticGeometry.BS3.Cellular.ConeCells
open import SyntheticGeometry.BS3.Octahedral.StarCaps.MiddleMinus.Cells
open import SyntheticGeometry.BS3.Octahedral.NumericNormalization
  using (reverse-singleton-contractible; normalized-long; normalized-first; normalized-last)

private
  variable ℓ : Level

abstract
  normalization-Iso : (Y : Type ℓ) → Iso (Code Y) (Y × Unit)
  normalization-Iso Y = Σ-cong-iso-snd λ y →
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (reverse-singleton-contractible y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (reverse-singleton-contractible y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (reverse-singleton-contractible y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (reverse-singleton-contractible y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (reverse-singleton-contractible y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    Σ-contractFstIso (normalized-long y))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

  normalization-vertex : {Y : Type ℓ} (d : Code Y)
    → fst (Iso.fun (normalization-Iso Y) d) ≡ fst d
  normalization-vertex d = refl
