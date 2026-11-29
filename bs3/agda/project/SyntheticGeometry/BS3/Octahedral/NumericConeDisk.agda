{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.NumericConeDisk where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import SyntheticGeometry.BS3.Octahedral.NumericDiskLabels
open import SyntheticGeometry.BS3.Octahedral.NumericDiskCells
open import SyntheticGeometry.BS3.Octahedral.NumericDiskNormalization

-- Exact deletion of the original distinguished chamber t00001.  The
-- whole remaining cone realization, including every apex and gluing
-- circle, is contracted by its complete mapping-out equivalence.
module Evaluation {ℓ : Level} (Y : Type ℓ) where
  module C = Cells Y

  abstract
    equivalence : (NumericDisk → Y) ≃ Y
    equivalence = compEquiv C.maps-code-equiv
      (compEquiv (isoToEquiv (disk-normalization-Iso Y))
        (Σ-contractSnd (λ _ → isContrUnit)))

    beta : (h : NumericDisk → Y) → fst equivalence h ≡ h disk-root
    beta h = disk-normalization-vertex (fst C.maps-code-equiv h) ∙ C.maps-code-vertex h

abstract
  disk-contractible : isContr NumericDisk
  disk-contractible .fst = disk-root
  disk-contractible .snd x = cong (λ h → h x)
    (sym (retEq E (λ _ → disk-root))
      ∙ cong (invEq E) (Evaluation.beta NumericDisk (λ _ → disk-root)
        ∙ sym (Evaluation.beta NumericDisk (idfun NumericDisk)))
      ∙ retEq E (idfun NumericDisk))
    where
    E : (NumericDisk → NumericDisk) ≃ NumericDisk
    E = Evaluation.equivalence NumericDisk

  disk-contractible-center : fst disk-contractible ≡ disk-root
  disk-contractible-center = refl

disk-contract : (x : NumericDisk) → disk-root ≡ x
disk-contract x = sym disk-contractible-center ∙ snd disk-contractible x

disk-unit : NumericDisk ≃ Unit
disk-unit = isoToEquiv (iso (λ _ → tt) (λ _ → disk-root) (λ _ → refl) disk-contract)
