{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.CommonFaceRadii where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit*; tt*)
import Cubical.HITs.Join as Jn
import Cubical.HITs.S1 as C
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.ThreeRayCones as Rays
import SyntheticGeometry.BS3.Physical.ThreeRayGraph as Draw
import SyntheticGeometry.BS3.Physical.OuterCone as Outer
import SyntheticGeometry.BS3.Physical.MarkedBoundary as B
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments

private
  variable ℓ : Level

module Graph {N A D V E : Type ℓ} (sa : isSet A) (sd : isSet D)
  (l r : E → V) (color : V → Labels N A D)
  (adj : (e : E) → Adjacent (color (l e)) (color (r e))) (a : A) (d : D) where
  module Ray = Rays.Coordinates {N = N} {A = A} {D = D}
    using (Allowed; tag; wire; node; segment-image)
  Marked : V → Type ℓ
  Marked v = Ray.Allowed (inl a) (color v) × Ray.Allowed (inr d) (color v)
  module Mark = B.Graph l r Marked (λ _ _ _ → Unit* {ℓ})
    using (Nodes; Edges; source; target; forget; module Face)
  graph : G.Graph V E l r → Space N A D
  graph = Draw.Draw.graph l r color adj
  colors : Mark.Nodes → Labels N A D
  colors (v , _) = color v
  adj' : (e : Mark.Edges) → Adjacent (colors (Mark.source e)) (colors (Mark.target e))
  adj' e = adj (e .fst)
  vertices : (v : Mark.Nodes)
    → graph (Mark.forget (G.vertex v)) ≡ Outer.Coordinates.ray (Ray.tag (colors v))
  vertices v = Ray.node (colors v)
  module Cones = Rays.Graph sa sd Mark.source Mark.target colors adj'
    (graph ∘ Mark.forget) vertices
    (λ e → Ray.segment-image (colors (Mark.source e)) (colors (Mark.target e)) (adj' e))
    using (radial; shared)
  axial = Cones.radial (inl a) (λ v → v .snd .fst)
  diagonal = Cones.radial (inr d) (λ v → v .snd .snd)
  change-center : isGroupoid (Jn.join A D) → (z : G.Graph Mark.Nodes Mark.Edges Mark.source Mark.target)
    → axial z ∙ cong Jn.inr (Jn.push a d) ≡ diagonal z
  change-center one = Cones.shared one a d (λ v → v .snd .fst) (λ v → v .snd .snd)

  module Face (e₀ e₁ e₂ : E) (p₀₁ : l e₀ ≡ l e₂) (p₁₂ : r e₀ ≡ l e₁) (p₂₃ : r e₁ ≡ r e₂)
    (x : Marked (l e₀)) (y : Marked (r e₀)) (z : Marked (r e₁)) where
    module Boundary = Mark.Face e₀ e₁ e₂ p₀₁ p₁₂ p₂₃ x y z tt* tt* tt*
      using (boundary; raw; boundary-agreement)
    prefix : (t : C.S¹) → graph (Boundary.raw t) ≡ graph (Mark.forget (Boundary.boundary t))
    prefix t = cong graph (sym (Boundary.boundary-agreement t))
    axial-boundary : (t : C.S¹) → graph (Boundary.raw t) ≡ Jn.inr (Jn.inl a)
    axial-boundary t = prefix t ∙ axial (Boundary.boundary t)
    diagonal-boundary : (t : C.S¹) → graph (Boundary.raw t) ≡ Jn.inr (Jn.inr d)
    diagonal-boundary t = prefix t ∙ diagonal (Boundary.boundary t)
    shared-boundary : isGroupoid (Jn.join A D) → (t : C.S¹)
      → axial-boundary t ∙ cong Jn.inr (Jn.push a d) ≡ diagonal-boundary t
    shared-boundary one t = sym (assoc (prefix t) (axial (Boundary.boundary t)) (cong Jn.inr (Jn.push a d)))
      ∙ cong (prefix t ∙_) (change-center one (Boundary.boundary t))
