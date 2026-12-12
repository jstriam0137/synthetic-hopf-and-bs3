{-# OPTIONS --safe --cubical --syntactic-equality=1 #-}
module Hopf.Carriers.UnitRefinementCarrier where

-- The finite unit condition is supported on a down-closed unit axis.
-- Extend its wall carrier by the full solid left-axis box off that axis.
-- This supplies the GLOBAL refinement required by the common theorem;
-- the image into the spherical boundary is needed only on the unit axis.
open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
open import Hopf.Spheres.Index using (AlgebraCase)
open import Hopf.Geometry.GridCells using (coordinate)
open import Hopf.Geometry.GridBoxes using (Box; Member; full-bounds; line-full)
open import Hopf.Geometry.GridUnitPrincipalCarriers using (UnitSide; left)
import Hopf.Carriers.FiniteGridCarrier as Input
import Hopf.Carriers.FiniteGridCarrierGeometry as Geometry
import Hopf.Geometry.GridMultiplicationData as Data
import Hopf.Geometry.GridUnitPrincipalCarriers as Axes
import Hopf.Geometry.GridUnitAxisRegions as Regions
import Hopf.Geometry.GridUnitAxisClips as Clips
import Hopf.Geometry.GridUnitCarrierData as Walls

module Construction (a : AlgebraCase) (algebra : Input.At.Data a)
  (side : UnitSide) where
  module D = Data.Construction a
    using (dimension; Grid; AmbientInput; AmbientFace; AmbientProper;
      ambient-weaken; ambient-rank)
  module A = Axes.Construction a
    using (Axis; AxisBoundary; axis-boundary-prop; moving)
  module R = Regions.Construction a using (axis-dec)
  module C = Clips.Construction a using (axisRoom; module W)
  module W = Walls.Construction a using (ambient-wall-box)
  module G = Geometry.Construction a algebra
    using (T; propT; inside; boxRegion; module W; module C; module Target;
      unitRefinement; wallInside; wallImage; selection; selectionFace;
      selectionRank; selectionProper; selectionIso; selected)

  fullBox : Box 128 D.dimension
  fullBox _ = full-bounds 128

  fullMember : (p : D.Grid) → Member fullBox p
  fullMember p i = line-full (coordinate p i)

  box : D.AmbientInput → Box 128 D.dimension
  box p with R.axis-dec side p
  ... | yes _ = W.ambient-wall-box (A.moving side p)
  ... | no _ = fullBox

  K : D.AmbientInput → D.AmbientInput → Type₀
  K p = G.W.holds (G.boxRegion (box p))

  propK : (p q : D.AmbientInput) → isProp (K p q)
  propK p = G.W.prop (G.boxRegion (box p))

  axisDown : {q p : D.AmbientInput} → D.AmbientFace q p →
    A.Axis side p → A.Axis side q
  axisDown = C.W.down (C.axisRoom side)

  insideK : (q p : D.AmbientInput) → D.AmbientProper q p →
    (r : D.AmbientInput) → K q r → K p r
  insideK q p face r member with R.axis-dec side p | R.axis-dec side q
  ... | yes onP | yes onQ = G.wallInside side q p face r member
  ... | yes onP | no offQ = Empty.rec (offQ (axisDown (D.ambient-weaken face) onP))
  ... | no offP | _ = fst member , fullMember (snd r)

  refinement : (p q : D.AmbientInput) → G.T p q → K p q
  refinement p q member with R.axis-dec side p
  ... | yes onP = G.unitRefinement side p onP q member
  ... | no offP = fst member , fullMember (snd q)

  image : (p : D.AmbientInput) → A.AxisBoundary side p →
    (q : D.AmbientInput) → K p q → A.AxisBoundary left q
  image p valid q member with R.axis-dec side p
  ... | yes onP = G.wallImage side p valid q member
  ... | no offP = Empty.rec (offP (fst valid))

  selected : (p : D.AmbientInput) → A.Axis side p →
    K p (G.selection side p)
  selected p onP with R.axis-dec side p
  ... | yes _ = G.selected side p onP
  ... | no offP = Empty.rec (offP onP)

  selectedFaces : (p : D.AmbientInput) → A.Axis side p →
    (q : D.AmbientInput) → D.AmbientFace q (G.selection side p) → K p q
  selectedFaces p onP q face = G.W.down (G.boxRegion (box p)) face (selected p onP)

  module Target (X : Type₀) where
    abstract
      solid : (p : D.AmbientInput) → isEquiv (G.C.const9 (K p) {X = X})
      solid p = G.Target.solidBox X (box p)
