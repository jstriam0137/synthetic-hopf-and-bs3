{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.MarkedDimension where

-- The actual finite axis, diagonal and flag marking covers preserve the
-- produced frame dimension.  The two native pushouts then give the exact
-- overlap and outer-total bounds used by the closed construction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.Constructors
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Pushout using (Pushout)
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.FiniteDimensions as Finite
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.FrameDimension as Frame
open import SyntheticGeometry.BS3.Octahedral.FiniteFlagOrbits using (finite-recursive)
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)
open import SyntheticGeometry.BS3.PlaneDimension using (plane-dimension)

private
  variable ℓP : Level

axes-finite : (T : C.Base) → isFinSet (C.Axes T)
axes-finite T = PT.rec isPropIsFinSet
  (λ e → EquivPresIsFinSet (invEquiv e) (finite-recursive 3))
  (C.axes-locally T)

diagonals-finite : (T : C.Base) → isFinSet (O.Diagonals T)
diagonals-finite T = PT.rec isPropIsFinSet
  (λ e → EquivPresIsFinSet (invEquiv e) (isFinSet× (Bool , isFinSetBool) (Bool , isFinSetBool)))
  (O.diagonals-locally T)

marks-finite : (T : C.Base) → isFinSet (C.Axes T × O.Diagonals T)
marks-finite T = isFinSet× (_ , axes-finite T) (_ , diagonals-finite T)

abstract
  axial-dimension : D.Dimension ℓP 3 F.Marks.Axial
  axial-dimension = Finite.finite-cover (λ w → C.Axes (w .fst)) 3
    (λ w → axes-finite (w .fst)) Frame.frame-dimension

  diagonal-dimension : D.Dimension ℓP 3 F.Marks.DiagonalFrames
  diagonal-dimension = Finite.finite-cover (λ w → O.Diagonals (w .fst)) 3
    (λ w → diagonals-finite (w .fst)) Frame.frame-dimension

  flag-dimension : D.Dimension ℓP 3 F.Marks.Flags
  flag-dimension = Finite.finite-cover (λ w → C.Axes (w .fst) × O.Diagonals (w .fst)) 3
    (λ w → marks-finite (w .fst)) Frame.frame-dimension

  overlap-dimension : D.Dimension ℓP 4 F.Marks.OrbitOverlap
  overlap-dimension = D.pushout 3 F.Marks.flag-axis F.Marks.flag-diagonal
    flag-dimension (D.weaken axial-dimension) (D.weaken diagonal-dimension)

  outer-dimension : (l : F.Marks.OrbitOverlap → Plane)
    → D.Dimension ℓP 5 (Pushout l F.Marks.forget-marks)
  outer-dimension l = D.pushout 4 l F.Marks.forget-marks overlap-dimension
    (D.weaken (D.weaken (D.weaken (plane-dimension _))))
    (D.weaken (D.weaken Frame.frame-dimension))
