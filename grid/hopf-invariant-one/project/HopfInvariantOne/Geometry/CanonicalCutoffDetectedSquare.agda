{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalCutoffDetectedSquare where

open import Cubical.Foundations.Prelude hiding (Square)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CanonicalSixStageShiftedArrow as Source
import HopfInvariantOne.Geometry.NamedShiftedCutoffArrow as Named
import HopfInvariantOne.Geometry.CanonicalToCutoffSourceDetection as Detect
import HopfInvariantOne.Geometry.CutoffSeventeenTowerMap as Compare
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRealized as Eight
import HopfInvariantOne.Geometry.DegreeSixteenCofiberReadType as Read
import HopfInvariantOne.Algebra.DetectedSecondarySquare as Natural

module At (tail : Source.Continuation) (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.E.Realization r) (one : Named.At.One r s) where
  private
    module A = Source.Actual tail using (module Q; module SH; module TH)
    module B = Named.At.With r s one using (module Q; module SH; module TH)
    module R = Compare.From.With tail r s one using (Chosen; choose; realize; module On)
  Square = Natural.Square {S = A.SH.Homology} {T = A.TH.Homology} {U = B.SH.Homology} {V = B.TH.Homology} A.Q.geometric-d₂ B.Q.geometric-d₂
  module From (v : Read.Reading) where
    module Chosen (m : R.Chosen) where
      private
        module L = R.On (R.realize m) using (sourceHomologyMap; targetHomologyMap; d₂-naturality-hom)
        module C = Detect.At.With.Chosen tail r s one v m using (z; nonzero)
      square : Square
      square .Natural.Square.source = L.sourceHomologyMap
      square .Natural.Square.target = L.targetHomologyMap
      square .Natural.Square.commutes x = cong (λ f → f .fst x) L.d₂-naturality-hom
      square .Natural.Square.point = C.z
      square .Natural.Square.detects = C.nonzero
    exists : PT.∥ Square ∥₁
    exists = PT.map Chosen.square R.choose
