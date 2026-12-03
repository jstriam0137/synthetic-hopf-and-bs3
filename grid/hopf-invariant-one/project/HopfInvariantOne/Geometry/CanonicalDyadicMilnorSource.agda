{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalDyadicMilnorSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; suc-≤-suc; ≤-sucℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
import HopfInvariantOne.Geometry.StableSphereFirstPrimitivePage as Page
import HopfInvariantOne.Geometry.StableSphereCofiberPrimitiveChart as Chart
import HopfInvariantOne.Geometry.DyadicAugmentationPrimitiveLine as Line
import HopfInvariantOne.Algebra.CubicFrobenius as Power
import HopfInvariantOne.Algebra.MayBinaryRectangleDegree as Pos
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as H

module Window (b w : ℕ) (room : w ≤ suc b) where
  open Page.Window b w room public using (Continuation; presentation)
  module In (j : ℕ) (ok : Power.twoPower j ≤ w) where
    private
      q = Power.twoPower j
      within : q ≤ 3 + b
      within = ≤-trans (≤-trans ok room) (2 , refl)
      inside : q < 5 + b
      inside = ≤-trans (suc-≤-suc within) ≤-sucℕ
      module C = Chart.At (3 + b) q within using (equivalence)
      module L = Line.At j (3 + b) inside using (equivalence; form; generator)
    module Actual (tail : Continuation) where
      private module P = Page.Window.In.Actual b w room q (Pos.twoPower-positive j) ok tail using (E₂; equivalence)
      E₂ = P.E₂
      private compare = compGroupEquiv P.equivalence C.equivalence
      equivalence : AbGroupEquiv E₂ (H.H.Homology j)
      equivalence = compGroupEquiv compare L.equivalence
      geometric-generator : E₂ .fst
      geometric-generator = invEq (compare .fst) L.form
      generator : equivalence .fst .fst geometric-generator ≡ H.class j
      generator = cong (L.equivalence .fst .fst) (secEq (compare .fst) L.form) ∙ L.generator
