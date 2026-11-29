{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.SmallOrbit where

-- Explicit small presentations of every vertex and both actual
-- pushouts.  The fibers are the original geometric fibers pulled back
-- over the small torsor model; the edge maps and comparison squares
-- are transported explicitly.  All Small* carriers live in Type₀.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
import Cubical.HITs.Pushout as P
import SyntheticGeometry.BS3.SmallTorsor as T
import SyntheticGeometry.BS3.PlaneDimension as PlaneSmall
import SyntheticGeometry.BS3.Octahedral.Rotations as Rot
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as R
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.Orbits as O
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)

private
  module Base = T.Presentation Rot.rotation-group using (Small; coordinates)
  base-equiv : Base.Small ≃ R.Base
  base-equiv = Base.coordinates .fst

SmallFrames : Type₀
SmallFrames = Σ Base.Small (λ b → F.FramesAt (base-equiv .fst b))
abstract
  frames : SmallFrames ≃ F.Frames
  frames = Σ-cong-equiv-fst {B = F.FramesAt} base-equiv

SmallAxis : Type₀
SmallAxis = Σ SmallFrames (λ w → R.Axes (frames .fst w .fst))
abstract
  axis : SmallAxis ≃ F.Marks.Axial
  axis = Σ-cong-equiv-fst {B = λ w → R.Axes (w .fst)} frames

SmallDiagonal : Type₀
SmallDiagonal = Σ SmallFrames (λ w → O.Diagonals (frames .fst w .fst))
abstract
  diagonal : SmallDiagonal ≃ F.Marks.DiagonalFrames
  diagonal = Σ-cong-equiv-fst {B = λ w → O.Diagonals (w .fst)} frames

SmallFlags : Type₀
SmallFlags = Σ SmallFrames (λ w → R.Axes (frames .fst w .fst) × O.Diagonals (frames .fst w .fst))
abstract
  flags : SmallFlags ≃ F.Marks.Flags
  flags = Σ-cong-equiv-fst {B = λ w → R.Axes (w .fst) × O.Diagonals (w .fst)} frames

small-flag-axis : SmallFlags → SmallAxis
small-flag-axis x = invEq axis (F.Marks.flag-axis (flags .fst x))
small-flag-diagonal : SmallFlags → SmallDiagonal
small-flag-diagonal x = invEq diagonal (F.Marks.flag-diagonal (flags .fst x))

SmallOverlap : Type₀
SmallOverlap = P.Pushout small-flag-axis small-flag-diagonal

abstract
  overlap-equiv : SmallOverlap ≃ F.Marks.OrbitOverlap
  overlap-equiv = P.pushoutEquiv small-flag-axis small-flag-diagonal F.Marks.flag-axis F.Marks.flag-diagonal
    flags axis diagonal
    (funExt (λ x → secEq axis (F.Marks.flag-axis (flags .fst x))))
    (funExt (λ x → secEq diagonal (F.Marks.flag-diagonal (flags .fst x))))

SmallPlane : Type₀
SmallPlane = PlaneSmall.SmallPlane
plane : SmallPlane ≃ Plane
plane = invEquiv PlaneSmall.plane-small-equiv

module Diagram (l : F.Marks.OrbitOverlap → Plane) where
  small-left : SmallOverlap → SmallPlane
  small-left x = invEq plane (l (overlap-equiv .fst x))
  small-right : SmallOverlap → SmallFrames
  small-right x = invEq frames (F.Marks.forget-marks (overlap-equiv .fst x))
  SmallTotal : Type₀
  SmallTotal = P.Pushout small-left small-right

  abstract
    total : SmallTotal ≃ P.Pushout l F.Marks.forget-marks
    total = P.pushoutEquiv small-left small-right l F.Marks.forget-marks overlap-equiv plane frames
      (funExt (λ x → secEq plane (l (overlap-equiv .fst x))))
      (funExt (λ x → secEq frames (F.Marks.forget-marks (overlap-equiv .fst x))))
