{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalEquatorReadback where

-- Parametric equatorial vertex readings of the retained diagonal chart.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (Discrete→isSet)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as J
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.ColoredChartCalibration as C
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as DP
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)

module Chart (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (sides : PT.∥ Side ≃ Bool ∥₁) where
  module Label = DP.Chart.Color A Side L k shapes sides using (color; edge-compatible; chamber-meets-cap)
  module Original = DP.Chart A Side L k shapes sides using (Equator; equivalence; disks; chart-readback)
  module Calibration = C.Chart (two-set sides) (two-discrete sides)
    (F.Signed.presentation A L)
    (vertices-set (Discrete→isSet (shape-discrete shapes))
      (λ j → isOfHLevelRespectEquiv 2 (invEquiv (k j)) (two-set sides)))
    Label.color Label.edge-compatible Label.chamber-meets-cap using (on-equator)
  ZeroNodes = Σ[ v ∈ S.Incidence.Vertex A L ] (Label.color v ≡ inr tt)
  abstract
    equatorial : (v : ZeroNodes)
      → Original.equivalence .fst (P.realization-vertex (fst v)) ≡ J.inr (G.vertex v)
    equatorial v = Original.chart-readback (P.realization-vertex (fst v))
      ∙ Calibration.on-equator Original.disks v
    equatorial-computes : (v : ZeroNodes)
      → equatorial v ≡ Original.chart-readback (P.realization-vertex (fst v))
        ∙ Calibration.on-equator Original.disks v
    equatorial-computes v = refl

module Coordinates (U : Base) (d : Diagonals U) =
  Chart (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d)
