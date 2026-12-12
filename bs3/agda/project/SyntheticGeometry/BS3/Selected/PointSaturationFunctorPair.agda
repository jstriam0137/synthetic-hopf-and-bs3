{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PointSaturationFunctorPair where

open import Cubical.Data.List.Base using ([]; _∷_)
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as Functor
import SyntheticGeometry.BS3.Selected.FunctorialCompositionRadial as FunctorRadial
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair
import SyntheticGeometry.BS3.Selected.PairReflectionDirectRadial as PairRadial
open import SyntheticGeometry.BS3.Selected.PointSaturation public
  using (pathAt; constantPath; sharePoint; inspectHfill; normalPoint; saturatePoint)
import SyntheticGeometry.BS3.Selected.PointSaturation as Engine

open Engine.WithRules
  (Engine.composition-rule (quote Functor.composition) (quote FunctorRadial.Unit.radial)
   ∷ Engine.pair-rule (quote Pair.unit) (quote PairRadial.Unit.radial)
   ∷ []) public
