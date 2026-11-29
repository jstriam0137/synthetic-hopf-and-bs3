{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Polar.MixedCompressionEquivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool)
open import Cubical.Relation.Nullary
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as D
import SyntheticGeometry.BS3.Octahedral.CoordinatedShapeInduction as I
import SyntheticGeometry.BS3.Polar.MixedCompression as M
import SyntheticGeometry.BS3.Polar.HexagonCompressionFinite as F

module Normalized = I.Coordinated M.Property F.standard

compression-is-equiv : {A Side : Type₀} (L : A → Type₀) (k : (j : A) → L j ≃ Side)
  → PT.∥ A ≃ S.Axis ∥₁ → PT.∥ Side ≃ Bool ∥₁ → M.Property A Side L k
compression-is-equiv = Normalized.merely M.property-prop

private
  CornerDiscrete : (A Side : Type₀) (L : A → Type₀) → ((j : A) → L j ≃ Side) → Type₀
  CornerDiscrete A Side L k = Discrete (D.Model.Corner A Side L (λ j → k j .fst))
  module Decisions = I.Coordinated CornerDiscrete F.corner-discrete

corner-discrete : {A Side : Type₀} (L : A → Type₀) (k : (j : A) → L j ≃ Side)
  → PT.∥ A ≃ S.Axis ∥₁ → PT.∥ Side ≃ Bool ∥₁ → CornerDiscrete A Side L k
corner-discrete = Decisions.merely (λ _ _ _ _ → isPropDiscrete)
