{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.DiagonalDisks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (inspect; [_]ᵢ)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; true; false; _≟_; true≢false; false≢true)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
open import SyntheticGeometry.Octahedral.FiniteCoordinates using (other; other-index; other-retraction)
import SyntheticGeometry.Cellular.CapLabels as C
open import SyntheticGeometry.Cellular.FlagSubcomplex
open import SyntheticGeometry.BS3.Octahedral.Consensus
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.DiagonalColor
open import SyntheticGeometry.BS3.Octahedral.CapCoordinates using (diagonal-keep; diagonal-cap-contractible)

import SyntheticGeometry.BS3.Octahedral.DiagonalKeep as Keep
open import SyntheticGeometry.BS3.Octahedral.CoordinatedShapeInduction

open import SyntheticGeometry.BS3.Octahedral.DiagonalStandardDisks public

module Normalize = Coordinated DiagonalDiskProperty standard-disks

diagonal-disks : {A Side : Type} (L : A → Type) (k : (j : A) → L j ≃ Side)
  → PT.∥ A ≃ S.Axis ∥₁ → PT.∥ Side ≃ Bool ∥₁ → DiagonalDiskProperty A Side L k
diagonal-disks = Normalize.merely
  (λ A Side L k → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _
    → isPropΠ λ _ → isPropΠ λ _ → isPropIsContr)
