{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.NumericDiskNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.Data.Sum as Sum
import Cubical.HITs.Pushout.Base as Pushout
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Octahedral.NumericPresentation as N
open import SyntheticGeometry.Cellular.FreeCells
open import SyntheticGeometry.BS3.Cellular.ConeCells
open import SyntheticGeometry.BS3.Cellular.SelectedConeCells
open import SyntheticGeometry.BS3.Octahedral.NumericDiskCells
open import SyntheticGeometry.BS3.Octahedral.NumericNormalization
  using (reverse-singleton-contractible; normalized-long; normalized-first; normalized-last)

private
  variable ℓ : Level

abstract
  disk-normalization-Iso : (Y : Type ℓ) → Iso (DiskCode Y) (Y × Unit)
  disk-normalization-Iso Y = Σ-cong-iso-snd λ y →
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
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    Σ-contractFstIso (normalized-long y))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

  disk-normalization-vertex : {Y : Type ℓ} (d : DiskCode Y)
    → fst (Iso.fun (disk-normalization-Iso Y) d) ≡ fst d
  disk-normalization-vertex d = refl
