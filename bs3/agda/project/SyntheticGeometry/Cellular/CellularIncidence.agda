{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.CellularIncidence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.S1 as C
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.FlagTopCochains as FT
import SyntheticGeometry.Cellular.WaveCochains as WC
import SyntheticGeometry.Cellular.CirclePairing as CP
import SyntheticGeometry.Cellular.OrientedSamples as OS
import SyntheticGeometry.Cellular.TriangleIntegration as TI

private
  variable
    ℓI ℓCell ℓQ ℓX : Level

module Flags (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (ori : (t : I) (x : F.Realization (presentation t)) → OS.Orientation (Q t x)) where
  module Geometry = FT.Flags I presentation Q
  module Orientations = OS.Flags I presentation Q ori
  module Cells (t : I) = F.Presentation (presentation t)

  module Charts (fc : Geometry.RegionCharts) (ec : Orientations.EdgeCharts)
    (fo : (d : Geometry.Regions) → ST.∣ fc d ∣₂ ≡ ori (fst d) (F.realization-apex (snd d)))
    (eo : (e : Orientations.EdgeIndices) → ST.∣ ec e ∣₂ ≡ ori (fst e)
      (F.realization-vertex (Cells.target (fst e) (snd e)))) (X : Pointed ℓX) where
    module Waves = WC.Flags I presentation Q fc X
    module Oriented = Orientations.Charts fc ec fo eo
    module Triangles = TI.Flags I presentation Q (Ω X)
    open Waves using (Weight; Faces; realize) public
    Sides = Orientations.EdgeIndices → Weight

    edge-weights : Sides → Triangles.Graph.Edges
    edge-weights m t e u = m (t , e) (invEq (ec (t , e)) u)
    graph-field : Sides → Waves.Boundary.Vertices → typ (Ω X)
    graph-field m = Triangles.Graph.realize (edge-weights m)
    differential : Sides → Faces
    differential m (t , d) q =
      (m (t , Cells.first t d) q ∙ m (t , Cells.last t d) q) ∙ sym (m (t , Cells.long t d) q)
    splice : Sides → Faces → Faces
    splice m n d q = differential m d q ∙ n d q

    boundary-value : (m : Sides) (d : Geometry.Regions)
      → PT.∥ ((x : C.S¹ × C.S¹)
        → graph-field m (Waves.Boundary.source (fst (Geometry.torus-chart fc) (d , x)))
          ≡ CP.value (differential m d) x) ∥₁
    boundary-value m (t , d) = PT.rec PT.squash₁
      (λ first → PT.rec PT.squash₁
        (λ middle → PT.map (build first middle) (Samples.last (edge-weights m)))
        (Samples.middle (edge-weights m)))
      (Samples.first (edge-weights m))
      where
      module Samples = Oriented.Region (Ω X) t d
      module Triangle = Triangles.Triangle (edge-weights m) t d
      build : ((q : C.S¹) → invEq (ec (t , Cells.first t d))
          (Triangle.first-sample (Triangle.start (fst (fc (t , d)) q))) ≡ q)
        → ((q : C.S¹) → invEq (ec (t , Cells.last t d))
          (Triangle.middle-sample (Triangle.start (fst (fc (t , d)) q))) ≡ q)
        → ((q : C.S¹) → invEq (ec (t , Cells.long t d))
          (Triangle.long-sample (Triangle.start (fst (fc (t , d)) q))) ≡ q)
        → (x : C.S¹ × C.S¹)
        → graph-field m (Waves.Boundary.source (fst (Geometry.torus-chart fc) ((t , d) , x)))
          ≡ CP.value (differential m (t , d)) x
      build first middle last (theta , q) =
        cong (λ b → graph-field m (Waves.Boundary.source b)) (Geometry.torus-chart-beta fc t d theta q)
        ∙ CP.wave-from-generator h (differential m (t , d) q) refl
          (sym (rUnit (cong h C.loop)) ∙ Triangle.generator (fst (fc (t , d)) q)
            ∙ cong₂ _∙_ (cong₂ _∙_ (cong (m (t , Cells.first t d)) (first q))
              (cong (m (t , Cells.last t d)) (middle q)))
              (cong sym (cong (m (t , Cells.long t d)) (last q)))
            ∙ lUnit (differential m (t , d) q)) theta
        where
        h : C.S¹ → typ (Ω X)
        h = Triangle.evaluate (fst (fc (t , d)) q)

    add-boundary : isFinSet Geometry.Regions → (m : Sides) (n : Faces)
      → PT.∥ (realize (splice m n) ≡ realize n) ∥₁
    add-boundary finite m n = Waves.add-boundary finite (differential m) (graph-field m) (boundary-value m) n
