{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ThreeRayMorphisms where

-- Literal conjugated graph edges are read in the three-ray coordinates.
-- Endpoint changes transport the complete adjacency witness.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Physical.ThreeRayGraph as Draw
import SyntheticGeometry.BS3.Physical.ThreeRayCones as C
import SyntheticGeometry.BS3.Physical.OuterCone as Outer
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments

private
  finish-square : {ℓ : Level} {Y : Type ℓ} {a b c d : Y}
    (p : a ≡ c) (q : b ≡ d) (r : a ≡ b) (s : c ≡ d)
    → Square r s p q → (p ∙∙ s ∙∙ sym q) ≡ r
  finish-square p q r s square = doubleCompPath-elim p s (sym q)
    ∙ cong (_∙ sym q) (Square→compPath square)
    ∙ sym (assoc r q (sym q))
    ∙ cong (r ∙_) (rCancel q) ∙ sym (rUnit r)

module Morphism {ℓ : Level} {N A D : Type ℓ}
  (Source Target : R.Diagram ℓ) (m : F.Morphism Source Target)
  (color : R.Vertices Target → Labels N A D)
  (adj : (e : R.Edges Target)
    → Adjacent (color (R.source Target e)) (color (R.target Target e))) where
  graph : R.Realization Target → Space N A D
  graph = Draw.Draw.graph (R.source Target) (R.target Target) color adj
  colors : R.Vertices Source → Labels N A D
  colors = color ∘ F.vertices m

  point : R.Vertices Target → R.Realization Target
  point = G.vertex
  arrow : (e : R.Edges Target) → point (R.source Target e) ≡ point (R.target Target e)
  arrow = G.edge

  near : (e : R.Edges Source)
    → Adjacent (colors (R.source Source e)) (colors (R.target Source e))
  near e = subst2 Adjacent (sym (cong color (F.left m e)))
    (sym (cong color (F.right m e))) (adj (F.edges m e))

  winding : (e : R.Edges Source)
    → point (F.vertices m (R.source Source e))
      ≡ point (F.vertices m (R.target Source e))
  winding e = cong point (F.left m e) ∙∙ arrow (F.edges m e)
    ∙∙ sym (cong point (F.right m e))

  read-edge : (e : R.Edges Source)
    → cong graph (winding e)
      ≡ segment (colors (R.source Source e)) (colors (R.target Source e)) (near e)
  read-edge e = cong-∙∙ graph (cong point (F.left m e))
      (arrow (F.edges m e)) (sym (cong point (F.right m e)))
    ∙ finish-square (cong (ray ∘ color) (F.left m e))
      (cong (ray ∘ color) (F.right m e)) _ _ square
    where
    square : Square (segment _ _ (near e)) (segment _ _ (adj (F.edges m e)))
      (cong (ray ∘ color) (F.left m e)) (cong (ray ∘ color) (F.right m e))
    square i j = segment (color (F.left m e i)) (color (F.right m e i))
      (subst2-filler Adjacent (sym (cong color (F.left m e)))
        (sym (cong color (F.right m e))) (adj (F.edges m e)) (~ i)) j

  step : (e : R.Edges Source)
    → cong graph (winding e) ∙ C.Coordinates.node (colors (R.target Source e))
      ≡ C.Coordinates.node (colors (R.source Source e))
        ∙ Outer.Coordinates.segment (C.Coordinates.tag (colors (R.source Source e)))
          (C.Coordinates.tag (colors (R.target Source e))) (C.Coordinates.wire _ _ (near e))
  step e = cong (_∙ C.Coordinates.node (colors (R.target Source e))) (read-edge e)
    ∙ C.Coordinates.segment-image _ _ (near e)
