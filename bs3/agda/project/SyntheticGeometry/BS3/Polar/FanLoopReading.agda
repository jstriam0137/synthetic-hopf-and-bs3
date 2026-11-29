{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.FanLoopReading where

-- The whole circle-valued reading of a colored incidence compression.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.HITs.S1.Base using (S¹; base; loop)
import Cubical.HITs.Join as J
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.PolygonWeights as W
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Physical.IncidenceFans as F

module Reading {ℓ : Level} (V : Type ℓ) (mark : V → base ≡ base) where
  weight : Bool ⊎ V → V → base ≡ base
  weight (inl true) x = mark x
  weight (inl false) x = refl
  weight (inr y) x = refl
  read : J.join Bool V → S¹
  read (J.inl b) = base
  read (J.inr x) = base
  read (J.push true x i) = mark x i
  read (J.push false x i) = base
  ray : (c : Bool ⊎ V) → base ≡ read (F.Coordinates.ray c)
  ray (inl b) = refl
  ray (inr x) = refl
  ray-natural : {c d : Bool ⊎ V} (p : c ≡ d)
    → ray c ∙ cong (λ c → read (F.Coordinates.ray c)) p ≡ ray d
  ray-natural {d = d} p = sym (Square→compPath (λ i j → ray (p i) j)) ∙ sym (lUnit (ray d))
  edge : (c : Bool ⊎ V) (x : V) (p : F.Coordinates.incident c x)
    → PathP (λ i → weight c x i ≡ read (F.Coordinates.draw c x p i)) (ray c) refl
  edge (inl true) x p i = refl
  edge (inl false) x p i = refl
  edge (inr y) x p i = refl

  module Graph {C S E : Type ℓ} (corner : E → C) (side : E → S)
    (color : C → Bool ⊎ V) (label : S → V)
    (incident : (e : E) → F.Coordinates.incident (color (corner e)) (label (side e))) where
    module Fan = F.Graph corner side color label incident using (diagram; compress)
    weights : E → base ≡ base
    weights e = weight (color (corner e)) (label (side e))
    comparison : (x : R.Realization Fan.diagram) → W.collapse weights x ≡ read (Fan.compress x)
    comparison (G.vertex (inl c)) = ray (color c)
    comparison (G.vertex (inr s)) = refl
    comparison (G.edge e i) = edge (color (corner e)) (label (side e)) (incident e) i
