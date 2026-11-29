{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.AxisFlagNormalCocycle where

-- The exact signed halfwalk endpoint, calibrated to the same physical
-- normal vertices and the actual cap-chart antipodal cocycle.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sum using (inl; inr; isSet⊎)
open import Cubical.Data.Unit using (tt; isSetUnit)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as Graph
import SyntheticGeometry.BS3.Physical.ParametricGraphReading as Parametric
import SyntheticGeometry.BS3.Polar.EndpointCalibration as Calibration
import SyntheticGeometry.BS3.Physical.SquareReadback as SquareReading
import SyntheticGeometry.BS3.Polar.MarkedCocycle as Cocycle
open import SyntheticGeometry.BS3.Polar.Base using (polar-swap)
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals; axes-set)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape; two-set; vertices-set)
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.AxisEquatorReadback as Read
import SyntheticGeometry.BS3.Octahedral.AxisEquatorialMark as Cube
import SyntheticGeometry.BS3.Octahedral.AxisPolar as Cap
import SyntheticGeometry.BS3.Octahedral.AxisAntipode as Antipode
import SyntheticGeometry.BS3.Octahedral.AxisPolygonMonodromy as Motion
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Signed
import SyntheticGeometry.BS3.Octahedral.FlagNormalChart as Chart
import SyntheticGeometry.BS3.Octahedral.FlagNormalReversal as Reversal
import SyntheticGeometry.BS3.Octahedral.SquareFlagNormalization as Normalization

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module N = Normalization.Marked U i d
    using (coordinate; bridge; normal; end; sub; a; seam;
      reflection; south-coordinate; south)
  module M = Motion.Chart (Axes U) (Signs U) i (torsor-shape U) (signs-locally U)
    using (raw; raw-diagram; subdivision; flip-node; node-along; raw-reflection-vertex; module Anti; module Model)
  module E₀ = E.Coordinates U i using (subdivision-vertex; module Raw)
  module C = Chart.Marked U i d using (equivalence; at-normal)
  module R = Read.Coordinates U i using (ZeroNodes; equatorial; module Label)
  module A = Signed.Signed (Axes U) (Signs U) (signs-locally U)
    using (antipode-vertex; flip-vertex)

  raw-node : Bool → M.Model.Node
  raw-node b = inr (Normalization.Marked.Labels.sides U i d .fst (inl b))
  zero : Bool → R.ZeroNodes
  zero b = E₀.Raw.node (raw-node b)
  zero-flipped : R.ZeroNodes
  zero-flipped = E₀.Raw.node (M.flip-node (raw-node true))
  module V = Cube.Chart.At (Axes U) (Signs U) i (torsor-shape U) (signs-locally U)
    (zero true) (zero-flipped .snd)
    using (zero-along; equator-path; square)

  zero-set : isSet R.ZeroNodes
  zero-set = isSetΣ (vertices-set (axes-set U) (λ j → two-set (signs-locally U j)))
    (λ _ → isProp→isSet (isSet⊎ (two-set (signs-locally U i)) isSetUnit _ _))
  raw-along : PathP (λ t → M.raw (M.Anti.signed-loop t))
    (G.vertex (raw-node true)) (G.vertex (M.flip-node (raw-node true)))
  raw-along t = G.vertex (M.node-along (raw-node true) t)
  zero-along : PathP (λ t → Read.Chart.ZeroNodes (Axes U) (M.Anti.signed-loop t .fst) i
    (torsor-shape U) (M.Anti.signed-loop t .snd)) (zero true) zero-flipped
  zero-along t = E.Chart.Raw.node (Axes U) (M.Anti.signed-loop t .fst) i
    (torsor-shape U) (M.Anti.signed-loop t .snd) (M.node-along (raw-node true) t)
  vertex-along : PathP (λ t → M.Anti.equator (M.Anti.signed-loop t))
    (G.vertex (zero true)) (G.vertex zero-flipped)
  vertex-along t = G.vertex (zero-along t)
  map-zero-path : PathP (λ t → Read.Chart.ZeroNodes (Axes U) (M.Anti.signed-loop t .fst) i
      (torsor-shape U) (M.Anti.signed-loop t .snd)) (zero true) zero-flipped
    → PathP (λ t → M.Anti.equator (M.Anti.signed-loop t))
        (G.vertex (zero true)) (G.vertex zero-flipped)
  map-zero-path p t = G.vertex (p t)
  vertex-path-agrees : V.equator-path ≡ fromPathP vertex-along
  vertex-path-agrees = cong (λ p → fromPathP (map-zero-path p))
    (isOfHLevelPathP' {A = λ t → Read.Chart.ZeroNodes (Axes U) (M.Anti.signed-loop t .fst) i
      (torsor-shape U) (M.Anti.signed-loop t .snd)} 1 zero-set _ _ V.zero-along zero-along)

  raw-end : M.flip-node (raw-node true) ≡ raw-node false
  raw-end = Reversal.Marked.node-commutes U i d (inr (inl true))
  zero-end : zero-flipped ≡ zero false
  zero-end = cong E₀.Raw.node raw-end
  delta : N.a (G.vertex (zero true)) ≡ G.vertex (zero false)
  delta = V.equator-path ∙ cong G.vertex zero-end

  sigma : (x : M.Model.Node) → N.sub (G.vertex x) ≡ G.vertex (E₀.Raw.node x)
  sigma = E₀.subdivision-vertex
  abstract
    raw-reading : (N.seam ∙ cong N.sub N.reflection) ∙ sigma (M.flip-node (raw-node true))
      ≡ cong N.a (sigma (raw-node true)) ∙ V.equator-path
    raw-reading = SquareReading.replace (N.seam ∙ cong N.sub N.reflection)
      (N.seam ∙ cong N.sub N.reflection) (sigma (M.flip-node (raw-node true)))
      (cong N.a (sigma (raw-node true))) (fromPathP vertex-along) V.equator-path refl
      (Motion.Chart.SubdivisionVertex.square (Axes U) (Signs U) i
        (torsor-shape U) (signs-locally U) (raw-node true)) (sym vertex-path-agrees)

  abstract
    natural-sigma : cong N.sub (cong G.vertex raw-end) ∙ sigma (raw-node false)
      ≡ sigma (M.flip-node (raw-node true)) ∙ cong G.vertex zero-end
    natural-sigma = Square→compPath (λ t j → sigma (raw-end t) j)
    raw-south-reading : N.south-coordinate ∙ sigma (raw-node false)
      ≡ cong N.a (sigma (raw-node true)) ∙ delta
    raw-south-reading = Calibration.paste (N.seam ∙ cong N.sub N.reflection)
      (cong N.sub (cong G.vertex raw-end)) (sigma (M.flip-node (raw-node true)))
      (sigma (raw-node false)) (cong N.a (sigma (raw-node true)))
      V.equator-path (cong G.vertex zero-end) raw-reading natural-sigma

  abstract
    normal-reading : (b : Bool) → N.bridge (J.inl b) ∙ sigma (raw-node b) ≡ C.at-normal b
    normal-reading b = (λ t → cong N.sub
        (Normalization.Marked.Relabel.normalization-vertex U i d (inr (inl b)) t) ∙ sigma (raw-node b))
      ∙ lUnit _

    south-reading : cong N.a (C.at-normal true) ∙ delta ≡ N.south ∙ C.at-normal false
    south-reading = Calibration.move-square N.a (N.bridge (J.inl true)) (N.bridge (J.inl false))
      (sigma (raw-node true)) (sigma (raw-node false)) N.south-coordinate delta
      (C.at-normal true) (C.at-normal false) (normal-reading true) (normal-reading false) raw-south-reading
