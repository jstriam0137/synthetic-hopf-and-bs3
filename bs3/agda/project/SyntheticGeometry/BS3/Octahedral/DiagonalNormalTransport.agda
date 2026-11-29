{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalNormalTransport where

-- Compare the exact mixed-polygon monodromy with the equatorial
-- vertex transport used by the original antipodal chart cocycle.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr; isSet⊎)
open import Cubical.Data.Unit using (tt; isSetUnit)
open import Cubical.Relation.Nullary using (Discrete→isSet)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as Graph
import SyntheticGeometry.BS3.Physical.ParametricGraphReading as Paths
import SyntheticGeometry.BS3.Physical.SquareReadback as Square
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as Mixed
import SyntheticGeometry.BS3.Octahedral.DiagonalPolygonMonodromy as M
import SyntheticGeometry.BS3.Octahedral.DiagonalMixedEquatorReadback as Read
import SyntheticGeometry.BS3.Octahedral.DiagonalEquatorialMark as Mark
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (shape-discrete)
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (two-set; vertices-set)

module Chart (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
  (shapes : PT.∥ A ≃ S.Axis ∥₁) (sides : PT.∥ Side ≃ Bool ∥₁)
  (signs : (j : A) → PT.∥ L j ≃ Bool ∥₁) where
  module Motion = M.Chart A Side L k shapes sides signs
    using (raw-diagram; raw; subdivision; raw-reflection; raw-reflection-vertex; node-along;
      module Motion)
  module Model = Mixed.Model A Side L (λ j → k j .fst) using (Corner; Node)
  module Reading = Read.Chart A Side L k shapes sides using (zero; subdivision; vertex)
  Zero : Motion.Motion.Parameters → Type
  Zero = Mark.Chart.Zero A Side L k shapes sides signs
  Equator : Type
  Equator = Motion.Motion.equator Motion.Motion.origin-parameters
  sub : Motion.raw Motion.Motion.origin-parameters → Equator
  sub = Reading.subdivision .fst
  anti : Equator → Equator
  anti = Motion.Motion.equator-reflection .fst

  module At (c : Model.Corner) where
    node : Model.Node
    node = inl c
    flipped : Model.Node
    flipped = inl (M.Chart.Reflection.flip-corner A Side L k shapes sides signs c)
    z : Zero Motion.Motion.origin-parameters
    z = Reading.zero node
    z′ : Zero Motion.Motion.origin-parameters
    z′ = Reading.zero flipped
    module Point = Mark.Chart.At A Side L k shapes sides signs z (z′ .snd)
      using (zero-along; equator-path; square)
    zero-along : PathP (λ t → Zero (Motion.Motion.signed-loop t)) z z′
    zero-along t = Read.Chart.zero A (Motion.Motion.pole p) (Motion.Motion.labels p)
      (Motion.Motion.coordinates p) shapes (p .fst .snd) (Motion.node-along node t)
      where p = Motion.Motion.signed-loop t
    zero-set : isSet (Zero Motion.Motion.origin-parameters)
    zero-set = isSetΣ (vertices-set (Discrete→isSet (shape-discrete shapes)) (λ j → two-set (signs j)))
      (λ v → isProp→isSet (isSet⊎ (two-set sides) isSetUnit _ _))
    same-zero-along : zero-along ≡ Point.zero-along
    same-zero-along = isOfHLevelPathP' {A = λ t → Zero (Motion.Motion.signed-loop t)}
      1 zero-set z z′ zero-along Point.zero-along
    raw-along : PathP (λ t → Motion.raw (Motion.Motion.signed-loop t)) (G.vertex node) (G.vertex flipped)
    raw-along t = G.vertex {V = Graph.Vertices (Motion.raw-diagram p)}
      {E = Graph.Edges (Motion.raw-diagram p)} {l = Graph.source (Motion.raw-diagram p)}
      {r = Graph.target (Motion.raw-diagram p)} (Motion.node-along node t)
      where p = Motion.Motion.signed-loop t
    map-zero-path : PathP (λ t → Zero (Motion.Motion.signed-loop t)) z z′
      → PathP (λ t → Motion.Motion.equator (Motion.Motion.signed-loop t)) (G.vertex z) (G.vertex z′)
    map-zero-path q t = G.vertex (q t)
    equator-along : PathP (λ t → Motion.Motion.equator (Motion.Motion.signed-loop t)) (G.vertex z) (G.vertex z′)
    equator-along = map-zero-path zero-along
    zero-path-readback : fromPathP equator-along ≡ Point.equator-path
    zero-path-readback = cong (λ q → fromPathP (map-zero-path q)) same-zero-along
    reading-along : PathP (λ t → Motion.subdivision (Motion.Motion.signed-loop t) .fst (raw-along t)
        ≡ equator-along t) (Reading.vertex node) (Reading.vertex flipped)
    reading-along t = Read.Chart.vertex A (Motion.Motion.pole p) (Motion.Motion.labels p)
      (Motion.Motion.coordinates p) shapes (p .fst .snd) (Motion.node-along node t)
      where p = Motion.Motion.signed-loop t
    seam : anti (sub (G.vertex node))
      ≡ sub (subst Motion.raw Motion.Motion.signed-loop (G.vertex node))
    seam = substCommSlice Motion.raw Motion.Motion.equator
      (λ p → Motion.subdivision p .fst) Motion.Motion.signed-loop (G.vertex node)
    raw-south : anti (sub (G.vertex node)) ≡ sub (G.vertex flipped)
    raw-south = seam ∙ cong sub (Motion.raw-reflection (G.vertex node))
    abstract
      raw-replacement : raw-south ≡ seam ∙ cong sub (fromPathP raw-along)
      raw-replacement = Square.map-left sub seam (Motion.raw-reflection (G.vertex node))
        (fromPathP raw-along) (Motion.raw-reflection-vertex node)
    abstract
      parametric-square : (seam ∙ cong sub (fromPathP raw-along)) ∙ Reading.vertex flipped
        ≡ cong anti (Reading.vertex node) ∙ fromPathP equator-along
      parametric-square = Paths.reading {Params = Motion.Motion.Parameters}
        Motion.raw Motion.Motion.equator (λ p → Motion.subdivision p .fst)
        Motion.Motion.signed-loop {x = G.vertex node} {x′ = G.vertex flipped}
        {y = G.vertex z} {y′ = G.vertex z′} raw-along equator-along
        (Reading.vertex node) (Reading.vertex flipped) reading-along
    abstract
      square : raw-south ∙ Reading.vertex flipped
        ≡ cong anti (Reading.vertex node) ∙ Point.equator-path
      square = Square.replace raw-south (seam ∙ cong sub (fromPathP raw-along))
        (Reading.vertex flipped) (cong anti (Reading.vertex node))
        (fromPathP equator-along) Point.equator-path raw-replacement parametric-square zero-path-readback
