{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridUnitAxisRank where

-- Actual rank bounds for unit-axis rooms and all compatible clips.
-- These connect the stage17 pair chart to stage9 (or stage8 on the
-- boundary) via ordinary bounded-stage stability.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using (List; []; _∷_)
import Cubical.Data.Nat.Order as O
open import Hopf.Spheres.Index using (AlgebraCase)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoundary
open import Hopf.Geometry.GridUnitPrincipalCarriers using (UnitSide)
import Hopf.Geometry.GridUnitPrincipalCarriers as Principal
import Hopf.Geometry.GridUnitAxisRegions as Regions
import Hopf.Geometry.GridUnitAxisClips as Clips

module Construction (a : AlgebraCase) where
  module G = Principal.Construction a
  module D = G.D
  module R = Regions.Construction a
  module A = Clips.Construction a
  module W = A.W

  axis-rank : (side : UnitSide) (p : D.AmbientInput) → G.Axis side p →
    D.ambient-rank p ≡ rank (G.moving side p)
  axis-rank side p member =
    sym (cong D.ambient-rank (R.embedded-moving side p member)) ∙
    G.embed-rank side (G.moving side p)

  axis-rank-bound : (side : UnitSide) (p : D.AmbientInput) → G.Axis side p →
    D.ambient-rank p O.≤ D.dimension
  axis-rank-bound side p member = subst (O._≤ D.dimension)
    (sym (axis-rank side p member)) (rank-bound (G.moving side p))

  axis-rank-below-nine : (side : UnitSide) (p : D.AmbientInput) → G.Axis side p →
    D.ambient-rank p O.< 9
  axis-rank-below-nine side p member =
    O.≤<-trans (axis-rank-bound side p member) (Principal.dimension-below-nine a)

  axis-boundary-rank : (side : UnitSide) (p : D.AmbientInput) → G.AxisBoundary side p →
    D.ambient-rank p O.< D.dimension
  axis-boundary-rank side p member = subst (O._< D.dimension)
    (sym (axis-rank side p (fst member))) (boundary-rank (G.moving side p) (snd member))

  axis-boundary-rank-below-eight : (side : UnitSide) (p : D.AmbientInput) → G.AxisBoundary side p →
    D.ambient-rank p O.< 8
  axis-boundary-rank-below-eight side p member =
    O.<≤-trans (axis-boundary-rank side p member) (O.pred-≤-pred (Principal.dimension-below-nine a))

  RankBound : ℕ → W.Region → Type₀
  RankBound k V = (p : D.AmbientInput) → W.holds V p → D.ambient-rank p O.< k

  inherit-clips : (side : UnitSide) (fs : List W.FacetPair) (b : W.Region) →
    W.Inclusion b (A.axisRoom side) →
    W.AllClips (λ V → W.Inclusion V (A.axisRoom side)) fs b
  inherit-clips side [] b j = W.clips-empty j
  inherit-clips side (f ∷ fs) b j = W.clips-step
    (inherit-clips side fs b j)
    (inherit-clips side fs (W.clip b (W.positive f)) (λ p h → j p (fst h)))
    (inherit-clips side fs (W.clip b (W.negative f)) (λ p h → j p (fst h)))

  abstract
    allAxisRoomInclusions : (side : UnitSide) →
      W.AllClips (λ V → W.Inclusion V (A.axisRoom side)) (A.movingWalls side) (A.axisRoom side)
    allAxisRoomInclusions side = inherit-clips side (A.movingWalls side) (A.axisRoom side) (λ p h → h)

    allAxisStageNine : (side : UnitSide) →
      W.AllClips (RankBound 9) (A.movingWalls side) (A.axisRoom side)
    allAxisStageNine side = W.map-all-clips
      (λ V j p h → axis-rank-below-nine side p (j p h)) (allAxisRoomInclusions side)
