{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CartesianFirstSlotAmbient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Pushout.Base using (inl; inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Geometry.WedgeEquivalence as Wedge
import HopfInvariantOne.Continuation.CartesianStaircaseHead as Head
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.StaircaseCartesianSlotReads as Read

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) where
  private
    r = suc (n + j)
    module L = Layers.At F G f g
    module V = L.L.V
    module Split = V.Next n i j (V.step n (suc i) j) (V.step-first n (suc i) j)
    module I = Slot.At F G f g
    module M = Head.At (f i) (g r)
    eq = L.L.L.equivalence (suc n) i j
    back = ≃∙map (invEquiv∙ eq)
    left : V.Cell i r →∙ L.L.L.WedgeLayers (suc n) i j
    left = inl , refl
    enter = back ∘∙ left
    cell = I.cell i r
    qs = PointedArrow.quotient (f i) ⋀→∙ PointedArrow.quotient (g r)
    via = PointedArrow.quotient (V.step (suc n) i j) ∘∙ V.S.first (suc n) i j
    ambient : (x : _) → (enter ∘∙ M.ambient-inclusion) .fst x ≡ via .fst x
    ambient x = cong (back .fst) (sym forward) ∙ retEq (eq .fst) (via .fst x)
      where
      forward : eq .fst .fst (via .fst x) ≡ inl (inr (inr x))
      forward = cong (Wedge.right (V.Cell i r) (L.L.L.equivalence n (suc i) j) .fst .fst) (Split.forward-ambient (inl x))
  module With (R : AbGroup ℓ-zero) (d : ℕ) where
    private
      module P = Exact.Functor R d
      module C = M.T.With R d
      module W = Read.At.Cell F G f g R d i r
      H : Pointed₀ → Type₀
      H = coHomRed d R
      pull : {X Y : Pointed₀} → X →∙ Y → H Y → H X
      pull = coHomFun∙ d
      local : (y : H (V.Cell i r)) → pull qs (pull cell y) ≡ pull M.ambient-inclusion y
      local y = cong (pull qs) (W.reads y) ∙ sym (M.With.base R d x)
        ∙ cong (pull M.ambient-inclusion) (secEq (C.chart .fst) y)
        where x = invEq (C.chart .fst) y
    abstract
      reads : (z : H (I.layer (suc n) i j)) →
        pull qs (pull (I.raw 0 (suc n) i j) z) ≡ pull via z
      reads z = cong (pull qs) (P.homotopy (I.raw 0 (suc n) i j) (enter ∘∙ cell) (λ _ → refl) z
        ∙ sym (P.compose cell enter z)) ∙ local (pull enter z) ∙ P.compose M.ambient-inclusion enter z
        ∙ P.homotopy (enter ∘∙ M.ambient-inclusion) via ambient z
