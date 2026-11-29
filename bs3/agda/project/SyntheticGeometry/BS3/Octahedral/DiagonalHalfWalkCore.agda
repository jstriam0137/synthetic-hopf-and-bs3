{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalHalfWalkCore where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr; isSet⊎; map)
open import Cubical.Relation.Nullary using (isProp¬; Discrete→isSet)
import SyntheticGeometry.BS3.Cellular.DirectedIncidence as DI
import SyntheticGeometry.BS3.Cellular.DirectedNaturality as N
import SyntheticGeometry.BS3.Cellular.DirectedOpposite as O
import SyntheticGeometry.BS3.Octahedral.DiagonalPolygonPeriod as P
import SyntheticGeometry.BS3.Octahedral.DiagonalPolygonOrientation as Orientation
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfTurnProperty as Iterate
import SyntheticGeometry.BS3.Octahedral.DiagonalIncidenceBit as Inc
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedReflection as Ref
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as Turns
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set; torsor-shape; two-discrete)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)

import SyntheticGeometry.BS3.Octahedral.DiagonalHalfWalkKernel as Kernel

module Marked (U : Base) (d : Diagonals U) (s : Poles U d) where
  axes-set : isSet (Axes U)
  axes-set = Discrete→isSet (shape-discrete (torsor-shape U))
  open Kernel.Chart (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
    axes-set (poles-locally U d) (signs-locally U)
    (two-discrete (poles-locally U d)) (Turns.axis-cycle U (fst s))
    (fst (Orientation.Marked.incidence-is-equiv U d s))
    (snd (Orientation.Marked.incidence-is-equiv U d s)) public
    using (module C; module Opposite; module Calibration; module Reflection; module Model; module Directed;
      Corner; Face; Dart; Node; set-corner; set-face)
  step-agrees : (x : Node) → Opposite.C.next x ≡ Directed.next x
  step-agrees (inl c) = refl
  step-agrees (inr f) = refl
  iterate-agrees : (n : ℕ) (x : Node)
    → Opposite.Advance.iterate n x ≡ Iterate.iterate Directed.next n x
  iterate-agrees zero x = refl
  iterate-agrees (suc n) x = iterate-agrees n (Opposite.C.next x)
    ∙ cong (Iterate.iterate Directed.next n) (step-agrees x)
  abstract
    period : (x : Node) → Opposite.Advance.iterate 6 x ≡ Opposite.h x
    period x = iterate-agrees 6 x ∙ P.Marked.hexagon-node-half U d s x

  module Half = Opposite.Period 6 period
  module HalfCalibration = Calibration.Period 6 period
  module Weights = Calibration.Walk
