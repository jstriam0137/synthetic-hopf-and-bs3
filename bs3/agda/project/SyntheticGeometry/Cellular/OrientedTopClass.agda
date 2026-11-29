{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.OrientedTopClass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
import Cubical.Data.FinSet.FiniteChoice as FC
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.FlagTopCochains as FT
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.OrientedSamples as OS
import SyntheticGeometry.Cellular.CellularIncidence as CI
import SyntheticGeometry.Cellular.MarkedDual as MD
import SyntheticGeometry.Cellular.ChamberCollection as CC

private
  variable
    ℓI ℓCell ℓQ ℓX : Level

module Family (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (ori : (t : I) (x : F.Realization (presentation t)) → OS.Orientation (Q t x)) where
  module Geometry = FT.Flags I presentation Q
  module Orientations = OS.Flags I presentation Q ori
  module Incidence = CI.Flags I presentation Q ori

  record Charts : Type (ℓ-max (ℓ-max ℓI ℓCell) ℓQ) where
    field
      faces : Geometry.RegionCharts
      edges : Orientations.EdgeCharts
      faces-ok : (d : Geometry.Regions) → ST.∣ faces d ∣₂ ≡ ori (fst d) (F.realization-apex (snd d))
      edges-ok : (e : Orientations.EdgeIndices) → ST.∣ edges e ∣₂ ≡ ori (fst e)
        (F.realization-vertex (F.Presentation.target (presentation (fst e)) (snd e)))
  open Charts public

  choose : isFinSet Geometry.Regions → isFinSet Orientations.EdgeIndices → PT.∥ Charts ∥₁
  choose ff ef = PT.rec PT.squash₁
    (λ f → PT.map (λ e → record
      { faces = λ d → fst (f d)
      ; edges = λ a → fst (e a)
      ; faces-ok = λ d → snd (f d)
      ; edges-ok = λ a → snd (e a) }) edge-choice)
    face-choice
    where
    inhabited : {X : Type ℓQ} (o : OS.Orientation X)
      → PT.∥ (Σ[ c ∈ _ ] ST.∣ c ∣₂ ≡ o) ∥₁
    inhabited = ST.elim (λ _ → isProp→isSet PT.squash₁) (λ c → PT.∣ c , refl ∣₁)
    face-choice = FC.choice (Geometry.Regions , ff)
      (λ d → Σ[ c ∈ _ ] ST.∣ c ∣₂ ≡ ori (fst d) (F.realization-apex (snd d)))
      (λ d → inhabited (ori (fst d) (F.realization-apex (snd d))))
    edge-choice = FC.choice (Orientations.EdgeIndices , ef)
      (λ e → Σ[ c ∈ _ ] ST.∣ c ∣₂ ≡ ori (fst e)
        (F.realization-vertex (F.Presentation.target (presentation (fst e)) (snd e))))
      (λ e → inhabited (ori (fst e) (F.realization-vertex (F.Presentation.target (presentation (fst e)) (snd e)))))

  module Construction (positive : (t : I) → F.Presentation.Triangle (presentation t) → Bool)
    (charts : Charts) (X : Pointed ℓX)
    (ff : isFinSet Geometry.Regions) (ef : isFinSet Orientations.EdgeIndices) where
    module Dual = MD.Family I presentation positive
    module Cochains = Incidence.Charts (faces charts) (edges charts) (faces-ok charts) (edges-ok charts) X
    module Slides = Dual.Global.Calculus (isFinSet→Discrete ff) (isFinSet→Discrete ef) X
    module Evaluation = Slides.Realize (Geometry.Total → typ X) Cochains.realize (Cochains.add-boundary ff)
    module Collection = CC.Collection (isFinSet→Discrete ff) Dual.sign X
    open Collection using (Weight; Faces; put; zero-faces) public
    realize = Cochains.realize
    single : Geometry.Regions → Weight → Faces
    single root w = put root w zero-faces

    shift : isConnected 2 I
      → ((t : I) (u v : F.Presentation.Triangle (presentation t)) → PT.∥ Dual.Local.Walk t u v ∥₁)
      → (u v : Geometry.Regions) (w : Weight) (n : Faces)
      → PT.∥ (realize (put u w n) ≡ realize (put v w n)) ∥₁
    shift connected local u v w n = PT.rec PT.squash₁
      (λ walk → Evaluation.along-walk u v walk w n) (Dual.connected connected local v u)

    generation : (connected : isConnected 2 I)
      (local : (t : I) (u v : F.Presentation.Triangle (presentation t)) → PT.∥ Dual.Local.Walk t u v ∥₁)
      → D.Dimension ℓX 1 Geometry.Frame.Corners
      → D.Dimension ℓX 1 Geometry.Frame.Edges
      → D.Dimension ℓX 1 Geometry.Frame.Faces
      → isConnected 4 (typ X) → isConnected 3 (typ (Ω X))
      → (root : Geometry.Regions) (f : Geometry.Total → typ X)
      → PT.∥ (Σ[ w ∈ Weight ] f ≡ realize (single root w)) ∥₁
    generation connected local dv de dt cx cl root f = PT.rec PT.squash₁
      (λ { (n , p) → PT.map (λ { (w , q) → w , sym p ∙ q }) (Collect.generates ff n) })
      (Complete.complete f)
      where
      module Complete = Cochains.Waves.Complete dv de dt ff cx cl
      module Collect = Collection.Realize (Geometry.Total → typ X) realize root
        (λ f → shift connected local f root)
