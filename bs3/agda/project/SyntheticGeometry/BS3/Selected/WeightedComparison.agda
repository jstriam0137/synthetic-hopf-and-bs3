{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.WeightedComparison where

-- Glue the full marked central-frame computation to the original BR
-- profile, then descend the complete longitude diagrams.  The public
-- selected specialization supplies both geometric producers below.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.HopfStage as H
import SyntheticGeometry.BS3.Selected.EulerHopfInput as Input
import SyntheticGeometry.BS3.Selected.EulerPastedDiagram as Euler
import SyntheticGeometry.BS3.Selected.EulerUniformSpecialization as Actual
import SyntheticGeometry.BS3.Selected.EulerActionLongitudes as Angles
import SyntheticGeometry.BS3.Selected.EulerCoordinates as Coordinates
import SyntheticGeometry.BS3.Selected.ProjectiveRotations as Rotations
import SyntheticGeometry.BS3.Selected.NormalizerWeightedEuler as W
import SyntheticGeometry.BS3.Selected.BRLongitudePanel as BR
import SyntheticGeometry.BS3.Selected.BRWeightedDiagram as CD
import SyntheticGeometry.BS3.Selected.ProjectedDiamond as D
import SyntheticGeometry.BS3.Selected.LongitudeDiagram as L
import SyntheticGeometry.BS3.Selected.Join2 as J2

module Shape = L.Shape C

weighted : C → C → D.Framed C
weighted p s = ((W.weight p S.north , W.weight p S.south) ,
  (W.weight p s , W.weight p (S.invSusp s))) , W.send p s

phase-reading : (a b c d : C)
  → Input.read (W.Rotation.A.rotate (multiply a (conjugate (conjugate b)))
      (Input.longitude (Input.ratio c d))) ≡ Angles.index a b c d
phase-reading a b c d = Coordinates.rotation-coordinate
    (multiply a (conjugate (conjugate b))) (Input.longitude (Input.ratio c d))
  ∙ cong (multiply (conjugate (multiply a (conjugate (conjugate b)))))
      (Input.longitude-read (Input.ratio c d))
  ∙ cong (λ v → multiply (conjugate (multiply a v)) (Input.ratio c d)) (Rotations.bar-involution b)

module Comparison
  (profile : BR.marked ≡ Actual.actual-longitude)
  (central : (a b c d : C) → Euler.At.center-frame a b c d
    ≡ weighted (Angles.outer a b)
      (Input.read (W.Rotation.A.rotate (multiply a (conjugate (conjugate b)))
        (Input.longitude (Input.ratio c d))))) where

  euler-frame : (a b c d : C) → Shape.frame Euler.diagram a b c d
    ≡ CD.weighted Actual.actual-longitude a b c d
  euler-frame a b c d = Euler.At.frame-to-center a b c d ∙ central a b c d
    ∙ cong (weighted (Angles.outer a b)) (phase-reading a b c d)

  frames : (a b c d : C) → Shape.frame CD.Projection.cayley-dickson a b c d
    ≡ Shape.frame Euler.diagram a b c d
  frames a b c d = CD.cd-frame a b c d
    ∙ cong (λ p → CD.weighted p a b c d) profile ∙ sym (euler-frame a b c d)

  module Descent = Shape.Descent C-point C-connected C-groupoid
    CD.Projection.cayley-dickson Euler.diagram frames
  diagrams : CD.Projection.cayley-dickson ≡ Euler.diagram
  diagrams = Descent.equal

  picture-reading : (z : H.QuaternionicSpace) → D.draw Input.ratio z ≡ Input.picture z
  picture-reading (J.inl a) = refl
  picture-reading (J.inr b) = refl
  picture-reading (J.push a b i) = refl

  evaluation : (a x : H.QuaternionicSpace)
    → Input.action a x ≡ Input.picture (H.quaternionic-multiply a x)
  evaluation a x = sym (Euler.computes a x)
    ∙ cong (λ d → J2.evaluate (Shape.data-of d) a x) (sym diagrams)
    ∙ CD.Projection.projected-computes a x ∙ picture-reading (H.quaternionic-multiply a x)
