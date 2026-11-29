{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.ThreeRayGraph where

open import Cubical.Foundations.Prelude
import SyntheticGeometry.Cellular.CapGluing as G
open import SyntheticGeometry.BS3.Physical.ThreeRaySegments

module Draw {ℓ : Level} {N A D V E : Type ℓ} (l r : E → V)
  (color : V → Labels N A D)
  (adj : (e : E) → Adjacent (color (l e)) (color (r e))) where
  graph : G.Graph V E l r → Space N A D
  graph (G.vertex v) = ray (color v)
  graph (G.edge e i) = segment (color (l e)) (color (r e)) (adj e) i
