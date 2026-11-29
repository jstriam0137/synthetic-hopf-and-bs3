{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.PolarMaps where

-- The actual axial map and the original pole-corrected diagonal map.
-- Their groupoid fiber bounds are consequences of the same charts.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Polar.Assembly as Assembly
import SyntheticGeometry.BS3.Polar.OrientedChart as Oriented
open import SyntheticGeometry.BS3.Polar.Base using (PolarChart; polar-swap)
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as R
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.AxisPolarChart as A
import SyntheticGeometry.BS3.Octahedral.DiagonalPolarChart as D
import SyntheticGeometry.BS3.LowerGeometry.AxialSignMap as Axis

corrected-diagonal : (U : R.Base) (d : O.Diagonals U)
  → PolarChart (R.FlagFamily U) (Anti.reflection U .fst)
corrected-diagonal U d = Oriented.switch (D.diagonal-polar-chart U d)

axis-map : F.Marks.Axial → Plane
axis-map = Axis.plane-map

diagonal-map : F.Marks.DiagonalFrames → Plane
diagonal-map ((U , t) , d) = Assembly.chart-to-plane (corrected-diagonal U d) t

private
  module AxisFamily = Assembly.Marked R.Base R.base-groupoid R.FlagFamily
    (λ U → Anti.reflection U .fst) R.Axes O.axes-set A.axis-polar-chart
    using (marked-map-groupoid-fibres)
  module DiagonalFamily = Assembly.Marked R.Base R.base-groupoid R.FlagFamily
    (λ U → Anti.reflection U .fst) O.Diagonals O.diagonals-set corrected-diagonal
    using (marked-map-groupoid-fibres)

abstract
  axis-groupoid-fibres : isOfHLevelFun 3 axis-map
  axis-groupoid-fibres = AxisFamily.marked-map-groupoid-fibres

  diagonal-groupoid-fibres : isOfHLevelFun 3 diagonal-map
  diagonal-groupoid-fibres = DiagonalFamily.marked-map-groupoid-fibres

Agreement : Type₁
Agreement = (j : F.Marks.Flags)
  → axis-map (F.Marks.flag-axis j) ≡ diagonal-map (F.Marks.flag-diagonal j)

from-charts : ((U : R.Base) (i : R.Axes U) (d : O.Diagonals U) (t : F.FramesAt U)
  → Assembly.chart-to-plane (A.axis-polar-chart U i) t
    ≡ Assembly.chart-to-plane (corrected-diagonal U d) t) → Agreement
from-charts h ((U , t) , i , d) = h U i d t
