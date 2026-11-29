{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.WaveAddition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (Discrete)
open import Cubical.Homotopy.Loopspace using (Ω)
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.FlagTopCochains as FT
import SyntheticGeometry.Cellular.WaveCochains as WC
import SyntheticGeometry.Cellular.ChamberCollection as CC

private
  variable ℓI ℓCell ℓQ ℓY : Level

module Flags (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Realization (presentation t) → Type ℓQ)
  (charts : FT.Flags.RegionCharts I presentation Q) (Y : Pointed ℓY)
  (dec : Discrete (FT.Flags.Regions I presentation Q))
  (positive : FT.Flags.Regions I presentation Q → Bool)
  (root : FT.Flags.Regions I presentation Q) where
  module Addition = WC.LoopAddition I presentation Q charts Y
  module W = Addition.W
  module Collection = CC.Collection dec positive (Ω Y)
  open Collection using (Weight; plus; zero-faces; put; sum-weights; orient)
  single : Weight → W.Faces
  single w = put root w zero-faces
  chamber : Weight → W.Total → typ (Ω Y)
  chamber w = W.realize (single w)

  single-plus : (a b : Weight) → single (plus a b) ≡ (λ f q → single a f q ∙ single b f q)
  single-plus a b = funExt λ f → funExt λ q → at (CC.test dec root f) (a q) (b q)
    where
    at : (hit : Bool) (x y : Collection.DoubleLoops)
      → (if hit then orient (positive root) (x ∙ y) ∙ refl else refl)
        ≡ (if hit then orient (positive root) x ∙ refl else refl)
          ∙ (if hit then orient (positive root) y ∙ refl else refl)
    at true x y = cong (_∙ refl) (Collection.orient-plus (positive root) x y)
      ∙ sym (rUnit _) ∙ cong₂ _∙_ (rUnit _) (rUnit _)
    at false _ _ = rUnit refl
  chamber-sum : (a b : Weight) (x : W.Total) → chamber (plus a b) x ≡ chamber a x ∙ chamber b x
  chamber-sum a b x = cong (λ c → W.realize c x) (single-plus a b)
    ∙ Addition.eval-sum (single a) (single b) x
  four-minus-three : (a : Weight) (x : W.Total)
    → chamber a x ≡ chamber (sum-weights 4 (λ _ → a)) x
      ∙ sym (chamber (sum-weights 3 (λ _ → a)) x)
  four-minus-three a x = sym
    (cong (_∙ sym q) (chamber-sum a (sum-weights 3 (λ _ → a)) x)
      ∙ sym (assoc p q (sym q)) ∙ cong (p ∙_) (rCancel q) ∙ sym (rUnit p))
    where
    p = chamber a x
    q = chamber (sum-weights 3 (λ _ → a)) x
