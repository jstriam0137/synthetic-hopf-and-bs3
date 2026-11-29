{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridUnitAxisChart9 where

-- The unit-axis sphere chart stays on the literal product-cell poset.
-- Axis rooms and every compatible moving-wall clip are actual pair boxes.
-- Their actual rank bound constructs the box contraction at stage9.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (_+_)
import Cubical.Data.Nat.Order as O
open import Cubical.Data.List using (List; []; _∷_; length)
open import Hopf.Spheres.Index
open import Hopf.Geometry.GridUnitPrincipalCarriers using (UnitSide)
open import Hopf.Geometry.WallSuspensionModel
open import Hopf.Cochains.SuspensionDescent using (constantFunction)
import Hopf.Geometry.GridUnitAxisClips as Clips
import Hopf.Geometry.GridUnitAxisRank as Rank
import Hopf.Geometry.GridUnitPrincipalCarriers as Principal
import Hopf.Geometry.GridMultiplicationData as Data
import Hopf.Geometry.GridAxisWalls as Axis
import Hopf.Geometry.GridWallRegions as Regions
import Hopf.Geometry.GridProductBoxAssembly as Product
import Hopf.Cochains.ProductRegionSections9 as Boxes
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Cochains.BoundedRegionEquivalence as RegionEquivalence
import Hopf.Geometry.WallSections9 as Walls

module Construction (a : AlgebraCase) (side : UnitSide) where
  module D = Data.Construction a
    using (dimension; AmbientInput; AmbientProper; AmbientFace;
      ambient-weaken; ambient-rank; ambient-face-refl)
  module G = Principal.Construction a
    using (Axis; AxisBoundary; moving; axis-boundary-prop)
  module A = Clips.Construction a
    using (axisRoom; movingWalls; moving-face; allAxisRegionClips; axisWalls;
      axis-boundary-in-walls; walls-in-axis-boundary)
  module W = Regions.Construction D.AmbientInput D.AmbientFace
  module P = Product.Construction 128 D.dimension D.dimension (127 , refl)
    using (RegionAssembly)
  module F = Axis.Construction D.AmbientInput D.AmbientFace 128 (127 , refl)
    using (coordinate-wall-count)
  module K = Rank.Construction a
    using (axis-rank-below-nine; allAxisRoomInclusions)
  module C = Cochains.Construction D.AmbientInput D.AmbientProper
    D.AmbientFace D.ambient-weaken D.ambient-rank
    using (Cochain9; const9; res9; res-constant9)
  module B = Boxes.Construction 128 D.dimension D.dimension (127 , refl)
    using (RankBound; module Target)

  facets : List W.FacetPair
  facets = A.movingWalls side

  sphereDomain : Iso (WallSphere (length facets)) (Sphere a)
  sphereDomain = compIso
    (equivToIso (pathToEquiv (cong WallSphere
      (F.coordinate-wall-count D.dimension (G.moving side) (A.moving-face side)
        ∙ dimension-successor a))))
    (wallSphereIso (sphere-dimension a))

  module Target (X : Type₀) where
    module T = Walls.Construction.Target D.AmbientInput D.AmbientProper
      D.AmbientFace D.ambient-weaken D.ambient-face-refl D.ambient-rank X
      using (module Coefficients)
    module Coeff = T.Coefficients (A.axisRoom side) X
      (C.const9 (G.Axis side))
      using (CoefficientRoom; wallReference; wallModel)
    module BX = B.Target X

    abstract
      presentedCoefficients : (b : W.Region) → P.RegionAssembly b →
        W.Inclusion b (A.axisRoom side) → Coeff.CoefficientRoom b
      presentedCoefficients b tree j = j , good
        where
        bound : B.RankBound b
        bound p u = K.axis-rank-below-nine side p (j p u)

        regionGood : isEquiv (C.const9 (W.holds b) {X = X})
        regionGood = BX.solid b tree bound

        good : isEquiv (C.res9 j ∘ C.const9 (G.Axis side) {X = X})
        good = subst isEquiv (sym (funExt (C.res-constant9 j))) regionGood

    coefficientsFromClips : (fs : List W.FacetPair) (b : W.Region) →
      W.AllClips P.RegionAssembly fs b →
      W.AllClips (λ V → W.Inclusion V (A.axisRoom side)) fs b →
      W.AllClips Coeff.CoefficientRoom fs b
    coefficientsFromClips [] b (W.clips-empty tree) (W.clips-empty j) =
      W.clips-empty (presentedCoefficients b tree j)
    coefficientsFromClips (f ∷ fs) b
      (W.clips-step u p n) (W.clips-step ju jp jn) = W.clips-step
        (coefficientsFromClips fs b u ju)
        (coefficientsFromClips fs (W.clip b (W.positive f)) p jp)
        (coefficientsFromClips fs (W.clip b (W.negative f)) n jn)

    clippedCoefficients : W.AllClips Coeff.CoefficientRoom facets (A.axisRoom side)
    clippedCoefficients = coefficientsFromClips facets (A.axisRoom side)
      (A.allAxisRegionClips side) (K.allAxisRoomInclusions side)

    wallChart : NormalizedChart (WallSphere (length facets)) X
      (C.Cochain9 (W.holds (A.axisWalls side)) X)
      (Coeff.wallReference facets (A.axisRoom side) (λ p u → u))
    wallChart = Coeff.wallModel facets (A.axisRoom side) (λ p u → u)
      clippedCoefficients

    module BoundaryEquivalence = RegionEquivalence.Construction.Regions
      D.AmbientInput D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank
      (G.AxisBoundary side) (W.holds (A.axisWalls side))
      (G.axis-boundary-prop side) (W.prop (A.axisWalls side))
      (A.axis-boundary-in-walls side) (A.walls-in-axis-boundary side) X
      using (restrictionEquiv9)

    sphereChart : (Sphere a → X) ≃ C.Cochain9 (G.AxisBoundary side) X
    sphereChart = compEquiv (isoToEquiv (precomposeIso sphereDomain))
      (compEquiv (chart wallChart) BoundaryEquivalence.restrictionEquiv9)

    abstract
      sphereChartConstant : (x : X) →
        equivFun sphereChart (constantFunction x) ≡ C.const9 (G.AxisBoundary side) x
      sphereChartConstant x =
        cong (C.res9 (A.axis-boundary-in-walls side))
          (onConstants wallChart x ∙ C.res-constant9 (λ p u → fst u) x)
        ∙ C.res-constant9 (A.axis-boundary-in-walls side) x
