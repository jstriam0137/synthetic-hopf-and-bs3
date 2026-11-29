{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SyntheticGeometry.BS3.Selected.CarrierCirclePairComposition where

-- The exact circle/core/chart reflection cube at either pole.  The
-- composite chart is the existing native plane map definitionally.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierColumns as Columns
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair
import SyntheticGeometry.BS3.Selected.PairReflectionPasting as Pasting
import SyntheticGeometry.BS3.Selected.PairReflectionComposition as Composition

module Motion (input : Signed.Info not) (B : Type₀) (k : B) (b : Bool) where
  module D = Columns.Draw Bool not (input .fst) using (core)
  module E = Fixed.Motion.E input B k using (chart)
  module P = Fixed.Motion.P input B k using (plane)
  p = J.push true (not b)
  q = J.push false (not b)

  module Diagram = Pasting.Diagram D.core E.chart p q using (pasted)
  composition : Pair.natural P.plane p q ≡ Diagram.pasted
  composition = Composition.composition D.core E.chart p q
