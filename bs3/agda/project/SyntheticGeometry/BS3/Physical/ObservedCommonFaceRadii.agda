{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ObservedCommonFaceRadii where

-- An auxiliary common drawing whose complete radial data is expressed
-- in the same graph-table language as the retained cap chart.  The
-- literal graph, chamber centres and normal marked points are unchanged.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit*; tt*)
import Cubical.HITs.Join as J
import Cubical.HITs.S1 as Circle
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Cellular.GraphFunctor as F
import SyntheticGeometry.BS3.Physical.MarkedBoundary as B
import SyntheticGeometry.BS3.Physical.ChamberEdgeTables as Tables
import SyntheticGeometry.BS3.Physical.ThreeRayCones as Rays
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments

module Graph {ℓ : Level} {N A D V E : Type ℓ} (sa : isSet A) (sd : isSet D)
  (l r : E → V) (color : V → Labels N A D)
  (adj : (e : E) → Adjacent (color (l e)) (color (r e))) (a : A) (d : D) where
  Marked : V → Type ℓ
  Marked v = Rays.Coordinates.Allowed (inl a) (color v)
    × Rays.Coordinates.Allowed (inr d) (color v)
  module Mark = B.Graph l r Marked (λ _ _ _ → Unit* {ℓ})
    using (Nodes; Edges; source; target; Marked; forget; over; module Face)

  plain marked : R.Diagram ℓ
  R.Vertices plain = V
  R.Edges plain = E
  R.source plain = l
  R.target plain = r
  R.Vertices marked = Mark.Nodes
  R.Edges marked = Mark.Edges
  R.source marked = Mark.source
  R.target marked = Mark.target
  module Table = Tables.Tables marked plain using (View; Full; module View; module Colored)
  module Drawing = Table.Colored sa sd color adj using (graph; radius; module Cone)

  table : F.Morphism marked plain
  F.vertices table = fst
  F.edges table = fst
  F.left table e = refl
  F.right table e = refl
  observation : Table.View table
  observation = record
    { map = Mark.forget
    ; node = λ v → refl
    ; edge = λ e → Square→compPath
      (λ i j → doubleCompPath-filler refl (G.edge (fst e)) refl j i)
    }
  full : Table.Full
  full = table , observation
  graph : G.Graph V E l r → Space N A D
  graph = Drawing.graph

  axial : (z : Mark.Marked) → graph (Mark.forget z) ≡ J.inr (J.inl a)
  axial = Drawing.radius full (inl a) (λ v → v .snd .fst)
  diagonal : (z : Mark.Marked) → graph (Mark.forget z) ≡ J.inr (J.inr d)
  diagonal = Drawing.radius full (inr d) (λ v → v .snd .snd)
  change-center : isGroupoid (J.join A D) → (z : Mark.Marked)
    → axial z ∙ cong J.inr (J.push a d) ≡ diagonal z
  change-center one = Drawing.Cone.shared full one a d
    (λ v → v .snd .fst) (λ v → v .snd .snd)

  module Face (e₀ e₁ e₂ : E) (p₀₁ : l e₀ ≡ l e₂)
    (p₁₂ : r e₀ ≡ l e₁) (p₂₃ : r e₁ ≡ r e₂)
    (x : Marked (l e₀)) (y : Marked (r e₀)) (z : Marked (r e₁)) where
    module Boundary = Mark.Face e₀ e₁ e₂ p₀₁ p₁₂ p₂₃ x y z tt* tt* tt*
      using (left; right; outer; boundary; raw; boundary-agreement)
    prefix : (t : Circle.S¹) → graph (Boundary.raw t) ≡ graph (Mark.forget (Boundary.boundary t))
    prefix t = cong graph (sym (Boundary.boundary-agreement t))
    axial-boundary : (t : Circle.S¹) → graph (Boundary.raw t) ≡ J.inr (J.inl a)
    axial-boundary t = prefix t ∙ axial (Boundary.boundary t)
    diagonal-boundary : (t : Circle.S¹) → graph (Boundary.raw t) ≡ J.inr (J.inr d)
    diagonal-boundary t = prefix t ∙ diagonal (Boundary.boundary t)
    shared-boundary : isGroupoid (J.join A D) → (t : Circle.S¹)
      → axial-boundary t ∙ cong J.inr (J.push a d) ≡ diagonal-boundary t
    shared-boundary one t = sym (assoc (prefix t) (axial (Boundary.boundary t)) (cong J.inr (J.push a d)))
      ∙ cong (prefix t ∙_) (change-center one (Boundary.boundary t))
