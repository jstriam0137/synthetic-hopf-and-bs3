{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.HalfWalkCalibration where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sum using (_⊎_; isSet⊎)
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.DirectedNaturality as N
import SyntheticGeometry.BS3.Cellular.DirectedOpposite as O
import SyntheticGeometry.BS3.Cellular.PolygonWeights as W

module Calibrate {ℓ : Level} {V E D : Type ℓ} (setV : isSet V) (setE : isSet E)
  (a : N.System V E D)
  (unique : (d e : D) → N.corner a d ≡ N.corner a e → N.side a d ≡ N.side a e → d ≡ e)
  (rv : V ≃ V) (re : E ≃ E) (rd : D ≃ D)
  (vv : (d : D) → fst rv (N.corner a d) ≡ N.corner a (fst rd d))
  (ee : (d : D) → fst re (N.side a d) ≡ N.side a (fst rd d)) where
  module Opposite = O.Opposite setV setE a unique rv re rd vv ee
  module C = Opposite.C
  module A = Opposite.Advance
  module Weights = W.Directed V E D (N.corner a) (N.side a) (N.outgoing a)
    (N.corner-beta a) (N.side-beta a)
  module Walk = Weights.Walk (isSet⊎ setV setE)
  module Period (n : ℕ) (period : (x : V ⊎ E) → A.iterate n x ≡ Opposite.h x) where
    module Half = Opposite.Period n period
    corrected-vertex : (x : V ⊎ E)
      → cong (fst C.directed-chart) (A.walk n (G.vertex x)) ∙ Half.opposite (G.vertex x)
        ≡ Walk.corrected-half n x (Opposite.h x) (period x)
    corrected-vertex x = cong (cong (fst C.directed-chart) (A.walk n (G.vertex x)) ∙_)
        (Half.opposite-vertex x)
      ∙ assoc (cong (fst C.directed-chart) (A.walk n (G.vertex x)))
          (cong (fst C.directed-chart) (A.vertex-path n x)) (cong G.vertex (period x))
      ∙ cong (_∙ cong G.vertex (period x))
        (sym (cong-∙ (fst C.directed-chart) (A.walk n (G.vertex x)) (A.vertex-path n x))
          ∙ cong (cong (fst C.directed-chart)) (Walk.walk-computes n x))
      ∙ sym (Walk.corrected-half-readback n x (Opposite.h x) (period x))
