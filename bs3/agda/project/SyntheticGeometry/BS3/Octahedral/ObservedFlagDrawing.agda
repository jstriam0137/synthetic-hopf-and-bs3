{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.ObservedFlagDrawing where

-- Closed common drawings on the actual signed flag family.  All chamber
-- bounds, edge incidences and normal marked-point values are produced here.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; isSetBool)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as Susp
import Cubical.HITs.S1 as Circle
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Cellular.FlagPresentation as P
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; side-at; poles-locally)
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as AxisCore
import SyntheticGeometry.BS3.Octahedral.FlagSquareColors as SquareCore
import SyntheticGeometry.BS3.Octahedral.SquareTriangleSectors as NormalCore
import SyntheticGeometry.BS3.Physical.CapFlagCarriers as C
import SyntheticGeometry.BS3.Physical.ObservedChamberDrawings as D
import SyntheticGeometry.BS3.Physical.MarkedMaps as M
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments using (Space; ray)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Flag = F.Signed (Axes U) (Signs U) using (presentation; Triangles)
  module Normal = NormalCore.Marked U i d using (normal-vertex; normal-bit; read-normal; face-bit)
  module Square = SquareCore.Marked U i d using (mixed-side)
  module Axis = AxisCore.Raw (Axes U) (Signs U) i (shape-discrete (torsor-shape U)) using (on-side)
  module Carrier = C.Triangle (Axes U) (Signs U) (Poles U d) Bool
    (shape-discrete (torsor-shape U)) (axes-counted (torsor-shape U)) (shape-inhabited (torsor-shape U))
    (others-counted (torsor-shape U)) (others-inhabited (torsor-shape U))
    (two-discrete (poles-locally U d)) (side-at U d) i Normal.normal-bit
    using (which-normal; which-axis; which-diagonal; axial-first; priority; priority-compare;
      axial-permitted; diagonal-permitted; axial-apex; diagonal-apex; triangle-labels; axial-zero; module Edges)
  private
    signs-inhabited : (j : Axes U) → PT.∥ Signs U j ∥₁
    signs-inhabited j = PT.map (λ e → invEq e true) (signs-locally U j)
  module Edges = Carrier.Edges signs-inhabited isSetBool (two-set (signs-locally U i))
    using (axial-adjacent)
  module Drawing = D.Flag Flag.presentation (two-set (signs-locally U i)) (two-set (poles-locally U d))
    Carrier.axial-first Edges.axial-adjacent Carrier.which-normal Carrier.which-axis Carrier.which-diagonal
    (λ t r → Carrier.triangle-labels t r .fst)
    using (axial-drawing; diagonal-drawing; same; at-vertex; marked)

  Target = Space Bool (Signs U i) (Poles U d)
  axial diagonal : FlagFamily U → Target
  axial = Drawing.axial-drawing
  diagonal = Drawing.diagonal-drawing

  inner-is-groupoid : isGroupoid (J.join (Signs U i) (Poles U d))
  inner-is-groupoid = PT.rec isPropIsGroupoid
    (λ a → PT.rec isPropIsGroupoid
      (λ b → isOfHLevelRespectEquiv 3
        (invEquiv (compEquiv (isoToEquiv (J.Iso→joinIso (equivToIso a) (equivToIso b)))
          (compEquiv (invEquiv Susp.Susp≃joinBool) (invEquiv Susp.S¹≃SuspBool)))) Circle.isGroupoidS¹)
      (poles-locally U d)) (signs-locally U i)

  normal-color : (b : Bool) → Carrier.axial-first (Normal.normal-vertex b) ≡ inl b
  normal-color b = Carrier.axial-zero (Normal.normal-vertex b) (Axis.on-side _) (Square.mixed-side b)
    ∙ cong inl (Normal.read-normal b)
  at-normal : (b : Bool) → axial (P.realization-vertex (Normal.normal-vertex b)) ≡ J.inl b
  at-normal b = cong ray (normal-color b)

  agreement : (x : FlagFamily U) → axial x ≡ diagonal x
  agreement = Drawing.same inner-is-groupoid
  marked-agreement : M.Compare {src = P.realization-vertex ∘ Normal.normal-vertex} {dst = J.inl}
    (axial , at-normal) (diagonal , at-normal)
  marked-agreement = Drawing.marked inner-is-groupoid Normal.normal-vertex J.inl at-normal
