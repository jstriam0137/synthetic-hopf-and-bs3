{-# OPTIONS --safe --cubical --guardedness #-}
module SuspendedExtensionFactor where

-- A map from a positively suspended cofiber that vanishes on the
-- bottom cell factors over the top, at any suspension height.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import SuspendedCofiber using (module Exactness)
open import SuspendedClasses using (S; up∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
import LowMooreAdjoint as Single
open ST using (∣_∣₂)

module At {A B : Pointed₀} (d : A →∙ B) where
  module C = PointedArrow d
  p = connecting∙ (fst d)
  abstract
    factor : (k : ℕ) {Y : Pointed₀} (f : S (suc k) C.Cofiber →∙ Y) →
      ∣ f ∘∙ up∙ (suc k) C.quotient ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
      T.∥ Σ[ u ∈ (S (suc k) (S 1 A) →∙ Y) ]
        ∣ u ∘∙ up∙ (suc k) p ∣₂ ≡ ∣ f ∣₂ ∥₁
    factor zero {Y} f h = T.map (λ { (v , t) → Single.up v ,
      sym (cong ∣_∣₂ (Single.natural v p)) ∙ cong (ST.map Single.up) t
        ∙ cong ∣_∣₂ (Single.cancel f) })
      (Exactness.Factor.through-top d (Single.down f) (Single.lower-null f C.quotient h))
    factor (suc k) {Y} f h = T.map (λ { (v , t) → Single.up v ,
      sym (cong ∣_∣₂ (Single.natural v (up∙ (suc k) p))) ∙ cong (ST.map Single.up) t
        ∙ cong ∣_∣₂ (Single.cancel f) })
      (factor k (Single.down f) (Single.lower-null f (up∙ (suc k) C.quotient) h))
