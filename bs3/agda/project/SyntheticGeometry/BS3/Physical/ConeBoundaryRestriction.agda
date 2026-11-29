{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.ConeBoundaryRestriction where

-- The actual edge square used by OuterCone.section, exposed without
-- changing its Kan filler.  This interface lets endpoint paths transport
-- the dart equation and the full section square together.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.OuterCone as O

private
  variable ℓ : Level

edge-path : {Y : Type ℓ} {x y a b t : Y}
  (p : x ≡ y) (u : x ≡ a) (v : y ≡ b) (s : a ≡ b)
  (a₀ : a ≡ t) (a₁ : b ≡ t)
  → p ∙ v ≡ u ∙ s → s ∙ a₁ ≡ a₀
  → Square (u ∙ a₀) (v ∙ a₁) p refl
edge-path p u v s a₀ a₁ e w = compPath→Square
  (assoc p v a₁ ∙ cong (_∙ a₁) e ∙ sym (assoc u s a₁)
    ∙ cong (u ∙_) w ∙ rUnit (u ∙ a₀))

module Graph {N Q V E : Type ℓ} (l r : E → V) (tag : V → N ⊎ Q)
  (wire : (e : E) → O.Coordinates.Wire (tag (l e)) (tag (r e)))
  (f : G.Graph V E l r → J.join N Q)
  (node : (v : V) → f (G.vertex v) ≡ O.Coordinates.ray (tag v))
  (edge : (e : E) → cong f (G.edge e) ∙ node (r e)
    ≡ node (l e) ∙ O.Coordinates.segment (tag (l e)) (tag (r e)) (wire e)) where
  module Whole = O.Graph l r tag wire f node edge
  open O.Coordinates {N = N} {Q = Q}

  section-beta : (c : Whole.Cones) (e : E)
    → (λ i j → Whole.section c (G.edge e i) j)
      ≡ edge-path (cong f (G.edge e)) (node (l e)) (node (r e))
        (segment (tag (l e)) (tag (r e)) (wire e))
        (radius (c .fst) (tag (l e)) (c .snd .fst (l e)))
        (radius (c .fst) (tag (r e)) (c .snd .fst (r e)))
        (edge e) (walk (c .fst) (tag (l e)) (tag (r e)) (wire e)
          (c .snd .fst (l e)) (c .snd .fst (r e)) (c .snd .snd e))
  section-beta c e = refl
