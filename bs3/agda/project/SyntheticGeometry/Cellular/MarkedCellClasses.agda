{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.Cellular.MarkedCellClasses where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.SumFin.Base using (Fin)
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.OrientedSamples as OS
import SyntheticGeometry.Cellular.OrientedTopClass as OT
import SyntheticGeometry.Cellular.TopClassInvariant as Inv
import SyntheticGeometry.Cellular.FlagCoverDegree as Cover
import SyntheticGeometry.Cellular.ClosedIncidence as Closed
import SyntheticGeometry.Cellular.MarkedDual as MD
import SyntheticGeometry.Cellular.WaveZero as WZ

private
  variable ℓI ℓCell ℓQ ℓX ℓM ℓN : Level

module Family (ℓX : Level) (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (positive : (t : I) → F.Presentation.Triangle (presentation t) → Bool)
  (ori : (t : I) (x : F.Realization (presentation t)) → OS.Orientation (Q t x))
  (charts : OT.Family.Charts I presentation Q ori) where
  module Global = OT.Family I presentation Q ori using (module Geometry)
  Total = Global.Geometry.Total
  module Model (M : I → Type ℓM) where
    Base = Σ I M
    P : Base → F.Presentation ℓCell
    P (t , _) = presentation t
    Tangent : (j : Base) → F.Realization (P j) → Type ℓQ
    Tangent (t , _) = Q t
    Orientations : (j : Base) (x : F.Realization (P j)) → OS.Orientation (Tangent j x)
    Orientations (t , _) = ori t
    sign : (j : Base) → F.Presentation.Triangle (P j) → Bool
    sign (t , _) = positive t
    module Top = OT.Family Base P Tangent Orientations
      using (Charts; faces; module Geometry; module Orientations)
    module ChartPull = Cover.PullCharts I presentation Q ori Base fst using (pull)
    pulled : Top.Charts
    pulled = ChartPull.pull charts
    Regions = Top.Geometry.Regions
    Edges = Top.Orientations.EdgeIndices
    Domain = Σ[ w ∈ Total ] M (fst w)
    read : Domain → Top.Geometry.Total
    read ((t , x , q) , m) = (t , m) , x , q
    write : Top.Geometry.Total → Domain
    write ((t , m) , x , q) = (t , x , q) , m

    record Mark : Type (ℓ-max (ℓ-max (ℓ-max ℓI ℓM) (ℓ-max ℓCell ℓQ)) (ℓ-suc ℓX)) where
      field
        root : Regions
        finite-regions : isFinSet Regions
        finite-edges : isFinSet Edges
        connected-base : isConnected 2 Base
        dim-v : D.Dimension ℓX 1 Top.Geometry.Frame.Corners
        dim-e : D.Dimension ℓX 1 Top.Geometry.Frame.Edges
        dim-f : D.Dimension ℓX 1 Top.Geometry.Frame.Faces
    open Mark public

    module Class (X : Pointed ℓX) (mark : Mark) where
      module C = OT.Family.Construction Base P Tangent Orientations sign pulled X (finite-regions mark) (finite-edges mark)
        using (Weight; realize; single; generation; shift; module Collection)
      open C using (Weight) public
      module Collection = C.Collection using (zero-weight; zero-faces; put-null; sum-weights)
      raw : Weight → Top.Geometry.Total → typ X
      raw w = C.realize (C.single (root mark) w)
      value : Weight → Domain → typ X
      value w x = raw w (read x)
      generates : ((t : I) (u v : F.Presentation.Triangle (presentation t))
          → PT.∥ MD.Family.Local.Walk I presentation positive t u v ∥₁)
        → isConnected 4 (typ X) → isConnected 3 (typ (Ω X))
        → (g : Domain → typ X) → PT.∥ Σ[ w ∈ Weight ] g ≡ value w ∥₁
      generates local cx cl g = PT.map (λ { (w , p) → w , funExt λ x → funExt⁻ p (read x) })
        (C.generation (connected-base mark) (λ j → local (fst j))
          (dim-v mark) (dim-e mark) (dim-f mark) cx cl (root mark) (λ y → g (write y)))
      detects : isConnected 3 (typ (Ω X))
        → ((t : I) → Closed.Closed (MD.side-at (presentation t)) (positive t))
        → (a b : Weight) → value a ≡ value b → PT.∥ a ≡ b ∥₁
      detects cl closed a b p = Exact.detects a b (funExt λ x → funExt⁻ p (write x))
        where
        module Exact = Inv.Family.Construction Base P Tangent Orientations sign pulled X (finite-regions mark) (finite-edges mark)
          (dim-v mark) (dim-f mark) cl (λ j → closed (fst j)) (root mark) using (detects)
      zero-class : value Collection.zero-weight ≡ (λ _ → pt X)
      zero-class = funExt λ x → cong (λ n → C.realize n (read x))
        (Collection.put-null (root mark) Collection.zero-faces)
        ∙ funExt⁻ Zero.realize-zero (read x)
        where module Zero = WZ.Flags Base P Tangent (Top.faces pulled) X

  module Covering (M : I → Type ℓM) (N : I → Type ℓN) (drop : (t : I) → N t → M t)
    (markM : Model.Mark M) (markN : Model.Mark N) (X : Pointed ℓX) where
    module M = Model M using (Base; P; Tangent; pulled; Regions; Domain; root; finite-regions; module Top)
    module N = Model N using (Base; P; Tangent; pulled; Regions; Domain; root; finite-regions; finite-edges; connected-base; read)
    module CM = Model.Class M X markM using (Weight; value)
    module CN = Model.Class N X markN using (value; module Collection; module C)
    base : N.Base → M.Base
    base (t , n) = t , drop t n
    faces : N.Regions → M.Regions
    faces ((t , n) , d) = (t , drop t n) , d
    projection : N.Domain → M.Domain
    projection (w , n) = w , drop (fst w) n
    degree : ((t : I) (u v : F.Presentation.Triangle (presentation t))
        → PT.∥ MD.Family.Local.Walk I presentation positive t u v ∥₁)
      → (k : ℕ) → PT.∥ Fin k ≃ fiber faces (M.root markM) ∥₁ → (w : CM.Weight)
      → PT.∥ (λ x → CM.value w (projection x))
        ≡ CN.value (CN.Collection.sum-weights k (λ _ → w)) ∥₁
    degree local k count w = PT.map (λ p → funExt λ x → funExt⁻ p (N.read x))
      (Push.degree (M.root markM) k count w)
      where
      module Push = Cover.Cover.Classes.Push M.Base M.P M.Tangent (M.Top.faces M.pulled) X N.Base base
        (λ d → positive (fst (fst d)) (snd d))
        (M.finite-regions markM) (N.finite-regions markN) (N.root markN)
        (λ f → CN.C.shift (N.connected-base markN)
        (λ j → local (fst j)) f (N.root markN)) using (degree)
