{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.Closed where

-- Parameter-free selected comparison at the fixed current public loop
-- coordinate.  Both geometric producers are concrete full-square paths.
-- The quaternionic multiplication is the original HopfStage operation.
open import Cubical.Foundations.Prelude
import SyntheticGeometry.BS3.Selected.HopfStage as Stage
import SyntheticGeometry.BS3.Selected.EulerHopfInput as Input
import SyntheticGeometry.BS3.Selected.CarrierProfile as Profile
import SyntheticGeometry.BS3.Selected.EulerCentralFrame as Frame
import SyntheticGeometry.BS3.Selected.WeightedComparison as Comparison
import SyntheticGeometry.BS3.Selected.EulerComparison as EulerComparison
import SyntheticGeometry.BS3.Selected.SourceAlignedCoordinate as Coordinate

open Coordinate public using
  (Product; Null; Agreement; ProjectedProduct; attaching;
   comparison; pointed-comparison)

private
  module Weighted = Comparison.Comparison Profile.profile Frame.central

evaluation : (a x : Stage.QuaternionicSpace)
  → Input.action a x ≡ Input.picture (Stage.quaternionic-multiply a x)
evaluation = Weighted.evaluation

private
  module Euler = EulerComparison.FromEvaluation evaluation

projected-product : ProjectedProduct
projected-product = Euler.projected-product

product : Product
product = Coordinate.product-from-projected projected-product

attaching-null : Null
attaching-null = Coordinate.attaching-null projected-product

multiplication-agrees : Agreement
multiplication-agrees = Coordinate.multiplication-agrees projected-product

private
  module Consequences = Coordinate.FromProjected projected-product
open Consequences public using
  (associate; package; octonion-product; octonion-left-unit; octonion-right-unit;
   Family; total; projection; base-fiber; all-fibers; inclusion; module Plane)
