{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.FlagTopCochains where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substSubst⁻)
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base using (isFinSet)
import Cubical.Data.FinSet.FiniteChoice as FC
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.S1 as C
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.FlagDimension as FD
import SyntheticGeometry.Cellular.BoundaryCochains as BC
import SyntheticGeometry.Cellular.TorusCohomology as TC

private
  variable
    ℓI ℓCell ℓQ ℓC : Level

module Flags (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ) where
  module Cells (t : I) = F.Presentation (presentation t)
  module Frame = FD.FlagFrames I presentation Q
  module Boundary = BC.Family I (λ t → Cells.Triangle t × C.S¹)
    (λ t → F.Graph (presentation t)) (λ t → Cells.Triangle t)
    (λ t → F.boundary-map (presentation t)) (λ t → fst) Q

  Regions = Σ[ t ∈ I ] Cells.Triangle t
  region-fiber : Regions → Type _
  region-fiber (t , a) = Q t (F.realization-apex a)
  RegionCharts = (u : Regions) → C.S¹ ≃ region-fiber u
  Total = Frame.Total

  abstract
    torus-chart : RegionCharts → (Regions × TC.Torus) ≃ Boundary.Boundary
    torus-chart charts = compEquiv (isoToEquiv isom) (invEquiv Boundary.change-side)
      where
      isom : Iso (Regions × TC.Torus) Boundary.RightBoundary
      Iso.fun isom ((t , a) , x , y) = t , (a , x) , fst (charts (t , a)) y
      Iso.inv isom (t , (a , x) , q) = (t , a) , x , invEq (charts (t , a)) q
      Iso.sec isom (t , (a , x) , q) i = t , (a , x) , secEq (charts (t , a)) q i
      Iso.ret isom ((t , a) , x , y) i = (t , a) , x , retEq (charts (t , a)) y i

    torus-chart-beta : (charts : RegionCharts) (t : I) (a : Cells.Triangle t) (x y : C.S¹)
      → fst (torus-chart charts) ((t , a) , x , y)
        ≡ (t , (a , x) , subst (Q t) (sym (P.push (a , x))) (fst (charts (t , a)) y))
    torus-chart-beta charts t a x y =
      cong (invEq Boundary.change-side) (sym candidate-forward)
      ∙ retEq Boundary.change-side candidate
      where
      candidate : Boundary.Boundary
      candidate = t , (a , x) , subst (Q t) (sym (P.push (a , x))) (fst (charts (t , a)) y)
      candidate-forward : fst Boundary.change-side candidate ≡ (t , (a , x) , fst (charts (t , a)) y)
      candidate-forward i = t , (a , x) , substSubst⁻ (Q t) (P.push (a , x)) (fst (charts (t , a)) y) i

  module Coefficients (G : AbGroup ℓC) where
    Y = EM∙ G 3
    module T = TC.Coefficients G
    module N = BC.Normal Boundary.source Boundary.target Y

    raw : RegionCharts → (Regions → fst G) → Boundary.Boundary → typ (Ω Y)
    raw charts a u = T.single (a (fst z)) (snd z)
      where
      z = invEq (torus-chart charts) u

    realize : RegionCharts → (Regions → fst G) → Total → typ Y
    realize charts a x = N.cocycle (raw charts a) (fst Boundary.total-chart x)

    module Complete (dv : D.Dimension ℓC 1 Frame.Corners)
      (de : D.Dimension ℓC 1 Frame.Edges) (df : D.Dimension ℓC 1 Frame.Faces)
      (finite-regions : isFinSet Regions) where

      skeleton-dimension : D.Dimension ℓC 2 Boundary.Vertices
      skeleton-dimension = Frame.Graph.dimension 1 (D.weaken dv) de

      normalize-boundary : (charts : RegionCharts) (k : Boundary.Boundary → typ (Ω Y))
        → PT.∥ (Σ[ a ∈ (Regions → fst G) ] raw charts a ≡ k) ∥₁
      normalize-boundary charts k = PT.map build
        (FC.choice (Regions , finite-regions) (λ u → T.single (weights u) ≡ local u)
          (λ u → T.normalization (local u)))
        where
        local : Regions → TC.Torus → typ (Ω Y)
        local u x = k (fst (torus-chart charts) (u , x))
        weights : Regions → fst G
        weights u = T.coefficient (local u)
        build : ((u : Regions) → T.single (weights u) ≡ local u)
          → Σ[ a ∈ (Regions → fst G) ] raw charts a ≡ k
        build h = weights , funExt λ b →
          funExt⁻ (h (fst (invEq (torus-chart charts) b))) (snd (invEq (torus-chart charts) b))
          ∙ cong k (secEq (torus-chart charts) b)

      complete : (charts : RegionCharts) (f : Total → typ Y)
        → PT.∥ (Σ[ a ∈ (Regions → fst G) ] realize charts a ≡ f) ∥₁
      complete charts f = PT.rec PT.squash₁
        (λ { (k , m) → PT.map (finish k m) (normalize-boundary charts k) })
        (N.normalize
          (BC.dimension-null 2 skeleton-dimension Y (isConnectedEM {G' = G} 3))
          (BC.dimension-null 2 (D.weaken df) Y (isConnectedEM {G' = G} 3))
          (λ x → f (invEq Boundary.total-chart x)))
        where
        finish : (k : Boundary.Boundary → typ (Ω Y))
          → N.cocycle k ≡ (λ x → f (invEq Boundary.total-chart x))
          → (Σ[ a ∈ (Regions → fst G) ] raw charts a ≡ k)
          → Σ[ a ∈ (Regions → fst G) ] realize charts a ≡ f
        finish k m (a , p) = a , funExt λ x →
          cong (λ q → N.cocycle q (fst Boundary.total-chart x)) p
          ∙ funExt⁻ m (fst Boundary.total-chart x)
          ∙ cong f (retEq Boundary.total-chart x)

    Relation : RegionCharts → (Regions → fst G) → (Regions → fst G) → Type _
    Relation charts a b = N.Gauge (raw charts a) (raw charts b)

    complete-relation-forward : (charts : RegionCharts) (a b : Regions → fst G)
      → realize charts a ≡ realize charts b → Relation charts a b
    complete-relation-forward charts a b p = N.path-gauge (raw charts a) (raw charts b)
      (funExt λ x → sym (cong (N.cocycle (raw charts a)) (secEq Boundary.total-chart x))
        ∙ funExt⁻ p (invEq Boundary.total-chart x)
        ∙ cong (N.cocycle (raw charts b)) (secEq Boundary.total-chart x))

    complete-relation-backward : (charts : RegionCharts) (a b : Regions → fst G)
      → Relation charts a b → realize charts a ≡ realize charts b
    complete-relation-backward charts a b relation i x =
      N.gauge-path (raw charts a) (raw charts b) relation i (fst Boundary.total-chart x)
