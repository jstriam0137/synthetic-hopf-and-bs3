{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.TopClassInvariant where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin.Base using (Fin)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.OrientedSamples as OS
import SyntheticGeometry.Cellular.OrientedTopClass as OT
import SyntheticGeometry.Cellular.ExactIncidence as EI
import SyntheticGeometry.Cellular.ChamberIntegral as Integral
import SyntheticGeometry.Cellular.ClosedIncidence as Closed
import SyntheticGeometry.Cellular.MarkedDual as MD

private
  variable ℓI ℓCell ℓQ ℓX : Level

module Family (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (ori : (t : I) (x : F.Realization (presentation t)) → OS.Orientation (Q t x)) where
  module Top = OT.Family I presentation Q ori
  module Exact = EI.Flags I presentation Q ori
  module Construction (positive : (t : I) → F.Presentation.Triangle (presentation t) → Bool)
    (charts : Top.Charts) (X : Pointed ℓX)
    (ff : isFinSet Top.Geometry.Regions) (ef : isFinSet Top.Orientations.EdgeIndices)
    (dv : D.Dimension ℓX 1 Top.Geometry.Frame.Corners)
    (df : D.Dimension ℓX 1 Top.Geometry.Frame.Faces)
    (connected : isConnected 3 (typ (Ω X)))
    (closed : (t : I) → Closed.Closed (MD.side-at (presentation t)) (positive t))
    (root : Top.Geometry.Regions) where
    module TopConstruction = Top.Construction positive charts X ff ef
    module Exactness = Exact.Charts (Top.faces charts) (Top.edges charts)
      (Top.faces-ok charts) (Top.edges-ok charts) X dv df ff connected
    module Sum = Integral.Integral (isFinSet→Discrete ff) (isFinSet→Discrete ef)
      TopConstruction.Dual.side TopConstruction.Dual.sign X
    module Boundary = Closed.Family I presentation positive
    open TopConstruction using (Weight; realize; single)

    chamber : Weight → Top.Geometry.Total → typ X
    chamber w = realize (single root w)
    detects : (w v : Weight) → chamber w ≡ chamber v → PT.∥ w ≡ v ∥₁
    detects w v p = PT.rec PT.squash₁ enumerate (snd ff)
      where
      enumerate : Top.Geometry.Regions ≃ Fin (fst ff) → PT.∥ w ≡ v ∥₁
      enumerate e = PT.rec PT.squash₁
        (λ { (m , r) → PT.map (λ h → sym (Sum.total-single (fst ff) (invEquiv e) root w)
          ∙ cong (Sum.total (fst ff) (invEquiv e)) r ∙ h
          ∙ Sum.total-single (fst ff) (invEquiv e) root v)
          (Sum.stokes (Boundary.global closed) (fst ff) (invEquiv e) ef m (single root v)) })
        (Exactness.exact (single root w) (single root v) p)

    injective : (w v : ST.∥ Weight ∥₂)
      → ST.map chamber w ≡ ST.map chamber v → w ≡ v
    injective = ST.elim2 (λ w v → isProp→isSet (isPropΠ (λ _ → ST.squash₂ w v)))
      (λ w v p → Iso.inv ST.PathIdTrunc₀Iso
        (PT.rec PT.squash₁ (detects w v) (Iso.fun ST.PathIdTrunc₀Iso p)))
