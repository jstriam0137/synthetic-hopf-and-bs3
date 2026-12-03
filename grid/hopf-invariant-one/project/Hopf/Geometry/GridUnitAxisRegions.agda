{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridUnitAxisRegions where

-- Decidable ordinary axis regions, with their actual object/face
-- correspondence to the moving grid.  Equality of face proofs uses
-- ordinary hProp paths and is not a conversion rule.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (Dec; Dec×; yes; no)
open import Hopf.Spheres.Index using (AlgebraCase)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoundary
open import Hopf.Geometry.GridUnitPrincipalCarriers using (UnitSide; left; right)
import Hopf.Geometry.GridUnitPrincipalCarriers as Geometry
import Hopf.Geometry.GridWallRegions as Walls

module Construction (a : AlgebraCase) where
  module G = Geometry.Construction a
  module D = G.D
  module U = G.U
  module W = Walls.Construction D.AmbientInput D.AmbientFace

  axis-dec : (side : UnitSide) (q : D.AmbientInput) → Dec (G.Axis side q)
  axis-dec side q with face-dec (G.fixed side q) U.unit-grid
  ... | yes h = yes (G.face-to-unit h)
  ... | no absent = no λ eq → absent
    (subst (λ p → Face p U.unit-grid) (sym eq) (face-refl U.unit-grid))

  axis-boundary-dec : (side : UnitSide) (q : D.AmbientInput) → Dec (G.AxisBoundary side q)
  axis-boundary-dec side q = Dec× (axis-dec side q) (boundary-dec (G.moving side q))

  axisRegion : UnitSide → W.Region
  W.holds (axisRegion side) = G.AxisBoundary side
  W.prop (axisRegion side) = G.axis-boundary-prop side
  W.dec (axisRegion side) = axis-boundary-dec side
  W.down (axisRegion side) = G.axis-boundary-down side

  embedded-boundary : (side : UnitSide) (p : D.Grid) → Boundary p → G.AxisBoundary side (G.embed side p)
  embedded-boundary left p h = refl , h
  embedded-boundary right p h = refl , h

  embedded-moving : (side : UnitSide) (q : D.AmbientInput) → G.Axis side q →
    G.embed side (G.moving side q) ≡ q
  embedded-moving left q eq i = eq (~ i) , snd q
  embedded-moving right q eq i = fst q , eq (~ i)

  axis-object-iso : (side : UnitSide) →
    Iso (BoundaryCell 128 D.dimension) (Σ D.AmbientInput (G.AxisBoundary side))
  Iso.fun (axis-object-iso side) p = G.embed side (fst p) , embedded-boundary side (fst p) (snd p)
  Iso.inv (axis-object-iso side) q = G.moving side (fst q) , snd (snd q)
  Iso.sec (axis-object-iso side) q = Σ≡Prop (G.axis-boundary-prop side)
    (embedded-moving side (fst q) (fst (snd q)))
  Iso.ret (axis-object-iso side) p = Σ≡Prop boundary-prop (G.moving-embed side (fst p))

  axis-face-iso : (side : UnitSide) (p q : D.Grid) →
    Iso (D.AmbientFace (G.embed side p) (G.embed side q)) (Face p q)
  Iso.fun (axis-face-iso left p q) = snd
  Iso.fun (axis-face-iso right p q) = fst
  Iso.inv (axis-face-iso side p q) = G.embed-face side
  Iso.sec (axis-face-iso left p q) h = refl
  Iso.sec (axis-face-iso right p q) h = refl
  Iso.ret (axis-face-iso side p q) h =
    D.ambient-face-prop (G.embed side p) (G.embed side q) _ h
