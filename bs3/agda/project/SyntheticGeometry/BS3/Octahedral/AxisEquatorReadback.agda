{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.AxisEquatorReadback where

-- Equatorial vertex values of the exact existing axial cap chart.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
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
import SyntheticGeometry.BS3.Octahedral.AxisColor as Color
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates

module Chart (A : Type) (L : A → Type) (i : A)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (signs : (j : A) → PT.∥ L j ≃ Bool ∥₁) where
  module Label = Color.Coloring A L (shape-discrete shapes) i using (color; edge-compatible; chamber-meets-cap)
  module Original = AP.Chart A L i shapes signs using (Equator; equivalence; disks; chart-readback)
  module Calibration = C.Chart (two-set (signs i)) (two-discrete (signs i))
    (F.Signed.presentation A L)
    (vertices-set (Discrete→isSet (shape-discrete shapes)) (λ j → two-set (signs j)))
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

module Coordinates (U : Base) (i : Axes U) =
  Chart (Axes U) (Signs U) i (torsor-shape U) (signs-locally U)
