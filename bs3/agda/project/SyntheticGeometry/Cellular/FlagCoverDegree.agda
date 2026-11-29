{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.FlagCoverDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.SumFin.Base using (Fin)
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.FlagTopCochains as FT
import SyntheticGeometry.Cellular.WaveCochains as WC
import SyntheticGeometry.Cellular.WaveRestriction as WR
import SyntheticGeometry.Cellular.ChamberCovers as CC
import SyntheticGeometry.Cellular.OrientedSamples as OS
import SyntheticGeometry.Cellular.OrientedTopClass as OT

private
  variable ℓI ℓJ ℓCell ℓQ ℓX : Level

module PullCharts (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (ori : (t : I) (x : F.Realization (presentation t)) → OS.Orientation (Q t x))
  (J : Type ℓJ) (m : J → I) where
  module Global = OT.Family I presentation Q ori
  module Pulled = OT.Family J (λ j → presentation (m j)) (λ j → Q (m j)) (λ j → ori (m j))
  pull : Global.Charts → Pulled.Charts
  Pulled.faces (pull c) (j , d) = Global.faces c (m j , d)
  Pulled.edges (pull c) (j , e) = Global.edges c (m j , e)
  Pulled.faces-ok (pull c) (j , d) = Global.faces-ok c (m j , d)
  Pulled.edges-ok (pull c) (j , e) = Global.edges-ok c (m j , e)

module Cover (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (charts : FT.Flags.RegionCharts I presentation Q) (X : Pointed ℓX)
  (J : Type ℓJ) (m : J → I) where
  module Restriction = WR.Flags I presentation Q charts X J m
  module Global = Restriction.Global
  module Pulled = Restriction.Pulled
  module Classes (positive : Global.Regions → Bool)
    (fg : isFinSet Global.Regions) (fp : isFinSet Pulled.Regions)
    (root : Pulled.Regions) where
    module Chambers = CC.Cover (isFinSet→Discrete fp) (isFinSet→Discrete fg)
      Restriction.forget-region positive X
    module Source = Chambers.Source
    module Target = Chambers.Target
    module Push (move : (f : Pulled.Regions) (w : Pulled.Weight) (a : Pulled.Faces)
      → PT.∥ (Pulled.realize (Source.put f w a) ≡ Pulled.realize (Source.put root w a)) ∥₁) where
      module Concentrate = Chambers.Realize (Pulled.Total → typ X) Pulled.realize root move
      degree : (r : Global.Regions) (k : ℕ)
        → PT.∥ Fin k ≃ fiber Restriction.forget-region r ∥₁ → (w : Global.Weight)
        → PT.∥ ((λ x → Global.realize (Target.put r w Target.zero-faces) (Restriction.forget x))
          ≡ Pulled.realize (Source.put root (Source.sum-weights k (λ _ → w)) Source.zero-faces)) ∥₁
      degree r k count w = PT.map (λ p →
        sym (Restriction.Cocycle.restriction (Target.put r w Target.zero-faces)) ∙ p)
        (Concentrate.restriction r k count w)
