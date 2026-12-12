{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridUnitAxisClips where

-- Every compatible moving-coordinate clip of a full unit-axis room is
-- an actual pair box.  The fixed unit coordinates may be interior mesh
-- vertices; only their first coordinate is on the positive outer facet.
open import Cubical.Foundations.Prelude hiding (empty; lower)
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.List using (List)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Nat.Order as O
open import Hopf.Spheres.Index using (AlgebraCase)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes
open import Hopf.Geometry.GridUnitPrincipalCarriers using (UnitSide; left; right)
import Hopf.Geometry.GridUnitPrincipalCarriers as Principal
import Hopf.Geometry.GridUnitAxisRegions as Regions
import Hopf.Geometry.GridProductCells as Product
import Hopf.Geometry.GridBoxCuts as Cuts
import Hopf.Geometry.GridBoxAssembly as Boxes
import Hopf.Geometry.GridProductBoxAssembly as PairBoxes

module Construction (a : AlgebraCase) where
  module G = Principal.Construction a
  module D = G.D
  module U = G.U
  module R = Regions.Construction a
  module P = PairBoxes.Construction 128 D.dimension D.dimension (127 , refl)
  module W = P.W
  module A = P.A

  axisRoom : UnitSide → W.Region
  W.holds (axisRoom side) = G.Axis side
  W.prop (axisRoom side) = G.axis-prop side
  W.dec (axisRoom side) = R.axis-dec side
  W.down (axisRoom left) h eq = G.face-to-unit (subst (Face _) eq (fst h))
  W.down (axisRoom right) h eq = G.face-to-unit (subst (Face _) eq (snd h))

  moving-face : (side : UnitSide) {p q : D.AmbientInput} →
    D.AmbientFace p q → Face (G.moving side p) (G.moving side q)
  moving-face left = snd
  moving-face right = fst

  movingWalls : UnitSide → List W.FacetPair
  movingWalls side = A.coordinate-walls D.dimension (G.moving side) (moving-face side)

  left-moving-walls : movingWalls left ≡ P.G.right-walls
  left-moving-walls = refl

  right-moving-walls : movingWalls right ≡ P.G.left-walls
  right-moving-walls = refl

  unitBox : Box 128 D.dimension
  unitBox = Cuts.cell-span U.unit-grid

  unit-member : (p : D.Grid) → p ≡ U.unit-grid → Member unitBox p
  unit-member p eq = subst (Member unitBox) (sym eq) (Cuts.span-here U.unit-grid)

  unit-equality : (p : D.Grid) → Member unitBox p → p ≡ U.unit-grid
  unit-equality p h = G.face-to-unit (Cuts.span-face U.unit-grid p h)

  axisBox : UnitSide → Box 128 D.dimension → Box 128 (D.dimension + D.dimension)
  axisBox left b = Product.box-product unitBox b
  axisBox right b = Product.box-product b unitBox

  axis-box-forward : (side : UnitSide) (b : Box 128 D.dimension) (p : D.AmbientInput) →
    G.Axis side p × Member b (G.moving side p) → Member (axisBox side b) (P.G.pair-coordinates p)
  axis-box-forward left b p h = Product.member-join unitBox b (fst p) (snd p)
    (unit-member (fst p) (fst h)) (snd h)
  axis-box-forward right b p h = Product.member-join b unitBox (fst p) (snd p)
    (snd h) (unit-member (snd p) (fst h))

  axis-box-backward : (side : UnitSide) (b : Box 128 D.dimension) (p : D.AmbientInput) →
    Member (axisBox side b) (P.G.pair-coordinates p) → G.Axis side p × Member b (G.moving side p)
  axis-box-backward left b p h = unit-equality (fst p) (fst parts) , snd parts
    where parts = Product.member-unjoin unitBox b (fst p) (snd p) h
  axis-box-backward right b p h = unit-equality (snd p) (snd parts) , fst parts
    where parts = Product.member-unjoin b unitBox (fst p) (snd p) h

  presentation : (side : UnitSide) (b : Box 128 D.dimension) (V : W.Region) →
    A.Matches V (λ p → G.Axis side p × Member b (G.moving side p)) → P.G.ProductBoxPresentation V
  presentation side b V matched = record
    { box = axisBox side b
    ; intoBox = λ p h → axis-box-forward side b p (fst (matched p) h)
    ; fromBox = λ p h → snd (matched p) (axis-box-backward side b p h)
    ; assembled = Boxes.assemble (D.dimension + D.dimension) (axisBox side b)
    }

  abstract
    allAxisBoxClips : (side : UnitSide) →
      W.AllClips P.G.ProductBoxPresentation (movingWalls side) (axisRoom side)
    allAxisBoxClips side = A.all-rectangular-clips D.dimension P.G.ProductBoxPresentation
      (G.moving side) (moving-face side) (G.Axis side) (axisRoom side)
      (λ p → (λ eq → eq , A.cube-member (G.moving side p)) , (λ pair → fst pair))
      (λ V b matched → presentation side b V matched)

    allAxisRegionClips : (side : UnitSide) →
      W.AllClips P.RegionAssembly (movingWalls side) (axisRoom side)
    allAxisRegionClips side = W.map-all-clips P.presented-assembly (allAxisBoxClips side)

  axisWalls : UnitSide → W.Region
  axisWalls side = W.walls (movingWalls side) (axisRoom side)

  walls-in-axis-boundary : (side : UnitSide) (p : D.AmbientInput) →
    W.holds (axisWalls side) p → G.AxisBoundary side p
  walls-in-axis-boundary side p h = fst h ,
    A.support-to-boundary D.dimension (G.moving side) (moving-face side) p (snd h)

  axis-boundary-in-walls : (side : UnitSide) (p : D.AmbientInput) →
    G.AxisBoundary side p → W.holds (axisWalls side) p
  axis-boundary-in-walls side p h = fst h ,
    A.boundary-to-support D.dimension (G.moving side) (moving-face side) p (snd h)
