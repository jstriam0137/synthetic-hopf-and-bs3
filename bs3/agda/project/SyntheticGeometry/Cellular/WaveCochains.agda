{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.WaveCochains where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base using (isFinSet)
import Cubical.Data.FinSet.FiniteChoice as FC
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.S1 as C
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.FlagTopCochains as FT
import SyntheticGeometry.Cellular.BoundaryCochains as BC
import SyntheticGeometry.Cellular.CirclePairing as CP

private
  variable
    ℓI ℓCell ℓQ ℓX : Level

-- The arbitrary-target cochains of CellularIncidence.  No truncation is
-- imposed on the target, the direction family, or its realization.
module Flags (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (charts : FT.Flags.RegionCharts I presentation Q) (X : Pointed ℓX) where
  module Geometry = FT.Flags I presentation Q
  module Boundary = Geometry.Boundary
  module Frame = Geometry.Frame
  module N = BC.Normal Boundary.source Boundary.target X
  open Geometry using (Regions; Total; torus-chart) public

  Weight = C.S¹ → typ (Ω (Ω X))
  Faces = Regions → Weight

  raw : Faces → Boundary.Boundary → typ (Ω X)
  raw n b = CP.value (n (fst z)) (snd z)
    where
    z = invEq (torus-chart charts) b

  raw-beta : (n : Faces) (d : Regions) (x : C.S¹ × C.S¹)
    → raw n (fst (torus-chart charts) (d , x)) ≡ CP.value (n d) x
  raw-beta n d x = cong (λ z → CP.value (n (fst z)) (snd z))
    (retEq (torus-chart charts) (d , x))

  realize : Faces → Total → typ X
  realize n x = N.cocycle (raw n) (fst Boundary.total-chart x)

  module Complete (dv : D.Dimension ℓX 1 Frame.Corners)
    (de : D.Dimension ℓX 1 Frame.Edges) (df : D.Dimension ℓX 1 Frame.Faces)
    (finite-regions : isFinSet Regions)
    (connected : isConnected 4 (typ X)) (loop-connected : isConnected 3 (typ (Ω X))) where
    module R = CP.Representatives X loop-connected

    normalize-boundary : (k : Boundary.Boundary → typ (Ω X))
      → PT.∥ (Σ[ n ∈ Faces ] raw n ≡ k) ∥₁
    normalize-boundary k = PT.map assemble
      (FC.choice (Regions , finite-regions)
        (λ d → Σ[ w ∈ Weight ] CP.value w ≡ local d)
        (λ d → R.all (local d)))
      where
      local : Regions → C.S¹ × C.S¹ → typ (Ω X)
      local d x = k (fst (torus-chart charts) (d , x))
      assemble : ((d : Regions) → Σ[ w ∈ Weight ] CP.value w ≡ local d)
        → Σ[ n ∈ Faces ] raw n ≡ k
      assemble w = (λ d → fst (w d)) , funExt λ b →
        funExt⁻ (snd (w (fst (invEq (torus-chart charts) b))))
          (snd (invEq (torus-chart charts) b))
        ∙ cong k (secEq (torus-chart charts) b)

    complete : (f : Total → typ X)
      → PT.∥ (Σ[ n ∈ Faces ] realize n ≡ f) ∥₁
    complete f = PT.rec PT.squash₁
      (λ { (k , p) → PT.map (finish k p) (normalize-boundary k) })
      (N.normalize
        (BC.dimension-null 2 (Frame.Graph.dimension 1 (D.weaken dv) de) X connected)
        (BC.dimension-null 2 (D.weaken df) X connected)
        (λ x → f (invEq Boundary.total-chart x)))
      where
      finish : (k : Boundary.Boundary → typ (Ω X))
        → N.cocycle k ≡ (λ x → f (invEq Boundary.total-chart x))
        → (Σ[ n ∈ Faces ] raw n ≡ k)
        → Σ[ n ∈ Faces ] realize n ≡ f
      finish k p (n , q) = n , funExt λ x →
        cong (λ h → N.cocycle h (fst Boundary.total-chart x)) q
        ∙ funExt⁻ p (fst Boundary.total-chart x)
        ∙ cong f (retEq Boundary.total-chart x)

  -- The geometric boundary computation is kept explicit: a graph graph-field
  -- is evaluated on this exact torus chart, not on a replacement probe.
  add-boundary : (finite-regions : isFinSet Regions)
    (differential : Faces) (graph-field : Boundary.Vertices → typ (Ω X))
    (readback : (d : Regions) → PT.∥ ((x : C.S¹ × C.S¹)
      → graph-field (Boundary.source (fst (torus-chart charts) (d , x)))
        ≡ CP.value (differential d) x) ∥₁)
    (n : Faces)
    → PT.∥ (realize (λ d q → differential d q ∙ n d q) ≡ realize n) ∥₁
  add-boundary finite-regions differential graph-field readback n = PT.map finish
    (FC.choice (Regions , finite-regions) _ readback)
    where
    splice : Faces
    splice d q = differential d q ∙ n d q
    finish : ((d : Regions) (x : C.S¹ × C.S¹)
      → graph-field (Boundary.source (fst (torus-chart charts) (d , x)))
        ≡ CP.value (differential d) x)
      → realize splice ≡ realize n
    finish h i x = N.gauge-path (raw splice) (raw n)
      (graph-field , (λ _ → refl) , relation) i (fst Boundary.total-chart x)
      where
      at-chart : (d : Regions) (x : C.S¹ × C.S¹)
        → raw splice (fst (torus-chart charts) (d , x)) ∙ refl
          ≡ graph-field (Boundary.source (fst (torus-chart charts) (d , x)))
            ∙ raw n (fst (torus-chart charts) (d , x))
      at-chart d (theta , q) = sym (rUnit _) ∙ raw-beta splice d (theta , q)
        ∙ CP.wave-sum (differential d q) (n d q) theta
        ∙ cong₂ _∙_ (sym (h d (theta , q))) (sym (raw-beta n d (theta , q)))
      relation : (b : Boundary.Boundary)
        → raw splice b ∙ refl ≡ graph-field (Boundary.source b) ∙ raw n b
      relation b = subst (λ e → raw splice e ∙ refl
        ≡ graph-field (Boundary.source e) ∙ raw n e)
        (secEq (torus-chart charts) b)
        (at-chart (fst (invEq (torus-chart charts) b)) (snd (invEq (torus-chart charts) b)))

module LoopAddition (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (charts : FT.Flags.RegionCharts I presentation Q) (Y : Pointed ℓX) where
  module W = Flags I presentation Q charts (Ω Y)
  module Addition = CP.CocycleAddition W.Boundary.source W.Boundary.target Y

  eval-sum : (a b : W.Faces) (x : W.Total)
    → W.realize (λ d q → a d q ∙ b d q) x ≡ W.realize a x ∙ W.realize b x
  eval-sum a b x = cong (λ k → W.N.cocycle k (fst W.Boundary.total-chart x))
    (funExt λ e → CP.wave-sum
      (a (fst (invEq (W.torus-chart charts) e)) (snd (snd (invEq (W.torus-chart charts) e))))
      (b (fst (invEq (W.torus-chart charts) e)) (snd (snd (invEq (W.torus-chart charts) e))))
      (fst (snd (invEq (W.torus-chart charts) e))))
    ∙ Addition.cocycle-sum (W.raw a) (W.raw b) (fst W.Boundary.total-chart x)
