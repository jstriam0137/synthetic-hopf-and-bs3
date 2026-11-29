{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.SquareFlagNormalization where

-- Whole signed halfwalk readings in the existing normal coordinate chart.
-- The endpoint path is produced from the actual subdivision monodromy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; isSetBool)
open import Cubical.Data.Sum using (inl; inr; isSet⊎)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphFunctor as GF
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Physical.GraphRelabelFunctor as RF
import SyntheticGeometry.BS3.Physical.SquareSubdivision as Sub
import SyntheticGeometry.BS3.Physical.HalfWalkReading as Reading
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape; two-set)
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as L
import SyntheticGeometry.BS3.Octahedral.FlagNormalChart as NC
import SyntheticGeometry.BS3.Octahedral.FlagNormalReversal as Rev
import SyntheticGeometry.BS3.Octahedral.FlagSquareArc as Arc
import SyntheticGeometry.BS3.Octahedral.AxisHalfWalk as H
import SyntheticGeometry.BS3.Octahedral.AxisPolygonMonodromy as M
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.AxisAntipode as A
import SyntheticGeometry.BS3.Octahedral.AxisPolar as P
import SyntheticGeometry.BS3.Octahedral.SignReflection as Flip

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  Sign = Signs U i
  module Labels = L.Marked U i d using (sides; nodes; edges; source-square)
  module Chart = NC.Marked U i d using (equivalence; target-square)
  module Square = Sub.Subdivision Bool Sign using (Node; Graph; diagram; equivalence; from-other)
  module Equator = E.Coordinates U i using (diagram; subdivision)
  module Motion = M.Chart (Axes U) (Signs U) i (torsor-shape U) (signs-locally U)
    using (raw; raw-sets; raw-reflection; flip-node; subdivision; module Anti; module Transfer)
  set-square : isSet Square.Node
  set-square = isSet⊎ (isSet× isSetBool (two-set (signs-locally U i)))
    (isSet⊎ isSetBool (two-set (signs-locally U i)))
  module Relabel = RF.Relabel Square.diagram Equator.diagram set-square
    (Motion.raw-sets Motion.Anti.origin-parameters) Labels.nodes Labels.edges
    Labels.source-square Chart.target-square using (morphism; normalization; normalization-vertex)
  sub : R.Realization Equator.diagram → P.axis-equator U i
  sub = Equator.subdivision .fst
  a : P.axis-equator U i → P.axis-equator U i
  a = A.axis-equator-reflection U i .fst
  coordinate : J.join Bool Sign → P.axis-equator U i
  coordinate x = sub (GF.realize Relabel.morphism (invEq Square.equivalence x))
  bridge : (x : J.join Bool Sign) → Chart.equivalence .fst x ≡ coordinate x
  bridge x = cong sub (Relabel.normalization (invEq Square.equivalence x))

  normal : R.Vertices Equator.diagram
  normal = inr (Labels.sides .fst (inl true))
  node : R.Realization Equator.diagram
  node = G.vertex normal
  endpoint : Labels.nodes .fst (inr (inl false)) ≡ Motion.flip-node normal
  endpoint = sym (Rev.Marked.node-commutes U i d (inr (inl true)))
  end : Path (R.Realization Equator.diagram) (G.vertex (Labels.nodes .fst (inr (inl false)))) (G.vertex (Motion.flip-node normal))
  end = cong G.vertex endpoint
  reflection : subst Motion.raw Motion.Anti.signed-loop node ≡ G.vertex (Motion.flip-node normal)
  reflection = Motion.raw-reflection node
  seam : a (sub node) ≡ sub (subst Motion.raw Motion.Anti.signed-loop node)
  seam = substCommSlice Motion.raw Motion.Anti.equator
    (λ p → Motion.subdivision p .fst) Motion.Anti.signed-loop node
  south-coordinate : a (coordinate (J.inl true)) ≡ coordinate (J.inl false)
  south-coordinate = (seam ∙ cong sub reflection) ∙ sym (cong sub end)

  ascend : (b : Bool) (q : Sign)
    → Path Square.Graph (G.vertex (inr (inl b))) (G.vertex (inr (inr q)))
  ascend b q = sym (G.edge ((b , q) , true)) ∙ G.edge ((b , q) , false)
  small-edge : (b : Bool) (q : Sign)
    → cong (invEq Square.equivalence) (J.push b q) ≡ ascend b q
  small-edge b q = cong-∙ Square.from-other (G.edge ((b , q) , false)) (sym (G.edge ((b , q) , true)))
  model-half : Sign → Path (J.join Bool Sign) (J.inl true) (J.inl false)
  model-half s = J.push true (Flip.flip U i s) ∙ sym (J.push false (Flip.flip U i s))

  module Signed (s : Sign) where
    module Raw = Arc.Marked U i s d using (q; normal-four-darts; flagged-square-half)
    module Half = H.Marked U i s using (halfwalk; raw-halfwalk; raw-halfwalk-vertex)
    module Transfer = Motion.Transfer Half.raw-halfwalk using (halfwalk-at)
    draw : cong coordinate (model-half s) ≡ cong sub Raw.normal-four-darts
    draw = cong (cong (sub ∘ GF.realize Relabel.morphism))
      (cong-∙ (invEq Square.equivalence) (J.push true Raw.q) (sym (J.push false Raw.q))
        ∙ cong₂ _∙_ (small-edge true Raw.q) (cong sym (small-edge false Raw.q)))
    abstract
      half-coordinate : Half.halfwalk (coordinate (J.inl true)) ∙ south-coordinate
        ≡ cong coordinate (model-half s)
      half-coordinate = cong (_∙ south-coordinate)
        (Transfer.halfwalk-at node
          ∙ cong (_∙ sym seam)
            (cong (cong sub)
              (Half.raw-halfwalk-vertex normal ∙ cong (_∙ sym reflection) Raw.flagged-square-half)
              ∙ cong-∙ sub (Raw.normal-four-darts ∙ end) (sym reflection)
              ∙ cong (_∙ sym (cong sub reflection)) (cong-∙ sub Raw.normal-four-darts end)))
        ∙ Reading.cancel-telescope (cong sub Raw.normal-four-darts) (cong sub end) (cong sub reflection) seam
        ∙ sym draw

  module Move = Reading.Move a bridge south-coordinate
  south : a (Chart.equivalence .fst (J.inl true)) ≡ Chart.equivalence .fst (J.inl false)
  south = Move.south-path
  halves : (s : Sign)
    → H.Marked.halfwalk U i s (Chart.equivalence .fst (J.inl true)) ∙ south
      ≡ cong (Chart.equivalence .fst) (model-half s)
  halves s = Move.halves (H.Marked.halfwalk U i s) (model-half s) (Signed.half-coordinate s)
