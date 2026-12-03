{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.StaircaseCartesianSlotReads where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Geometry.StaircaseLayerCohomologySum as Wedge
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Continuation.CartesianStaircaseCellChart as Cart
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Inc

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (R : AbGroup ℓ-zero) (d : ℕ) where
  private
    module I = Inc.At F G f g
    module L = Layers.At F G f g using (grid; module L)
    module W = Wedge.At L.grid R d using (coordinates; module On)
    module P = Exact.Functor R d using (compose; identity)
    H : Pointed₀ → Type₀
    H = coHomRed d R
    pull : {X Y : Pointed₀} → X →∙ Y → H Y → H X
    pull = coHomFun∙ d
    Wedges = L.L.L.WedgeLayers

  module Cell (i j : ℕ) where
    private
      module C = Cart.At (f i) (g j)
      c = C.With.chart R d
      e = C.X.equivalence
      back = ≃∙map (invEquiv∙ e)
      read-chart : (x : H (I.CF i ⋀∙ I.CG j)) → pull (I.cell i j) (c .fst .fst x) ≡ x
      read-chart x = sym (P.compose back C.vertex (c .fst .fst x))
        ∙ cong (pull back) (C.With.reads R d x)
        ∙ P.compose back (≃∙map e) x
        ∙ cong (λ h → pull h x) (≃∙→ret/sec∙ e .snd) ∙ P.identity _ x

    abstract
      reads : (z : H (L.L.V.Cell i j)) → pull (I.cell i j) z ≡ invEq (c .fst) z
      reads z = cong (pull (I.cell i j)) (sym (secEq (c .fst) z)) ∙ read-chart _

  private
    module Binary (A B : Pointed₀) where
      b = Wedge.Binary.read R d A B .fst .fst
      l : (x : H (A ⋁∙ₗ B)) → pull (inl , refl) x ≡ b x .fst
      l = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
      r : (x : H (A ⋁∙ₗ B)) → pull (inr , sym (push tt)) x ≡ b x .snd
      r = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

  coordinates : (p r i j : ℕ) → ((s : Slot (p + r)) → H (L.L.selected (p + r) i j s)) →
    H (I.CF (Inc.advance p i) ⋀∙ I.CG (r + j))
  coordinates zero zero i j v = invEq (Cart.At.With.chart (f i) (g j) R d .fst) (v tt)
  coordinates zero (suc r) i j v = invEq (Cart.At.With.chart (f i) (g (suc (r + j))) R d .fst) (v (left tt))
  coordinates (suc p) r i j v = coordinates p r (suc i) j (λ s → v (right s))

  private
    wedge-reads : (p r i j : ℕ) (x : H (Wedges (p + r) i j)) →
      pull (I.wedge p r i j) x ≡ coordinates p r i j (W.coordinates (p + r) i j x)
    wedge-reads zero zero i j x = Cell.reads i j x
    wedge-reads zero (suc r) i j x = sym (P.compose edge (inl , refl) x)
      ∙ cong (pull edge) (B.l x) ∙ Cell.reads i (suc (r + j)) (B.b x .fst)
      where
      edge = I.cell i (suc (r + j))
      module B = Binary (L.L.V.Cell i (suc (r + j))) (Wedges r (suc i) j)
    wedge-reads (suc p) r i j x = sym (P.compose side (inr , sym (push tt)) x)
      ∙ cong (pull side) (B.r x) ∙ wedge-reads p r (suc i) j (B.b x .snd)
      where
      side = I.wedge p r (suc i) j
      module B = Binary (L.L.V.Cell i (suc ((p + r) + j))) (Wedges (p + r) (suc i) j)

  abstract
    reads : (p r i j : ℕ) (x : H (I.layer (p + r) i j)) →
      pull (I.raw p r i j) x ≡ coordinates p r i j (W.On.values (p + r) i j x)
    reads p r i j x = sym (P.compose (I.wedge p r i j)
      (≃∙map (invEquiv∙ (L.L.L.equivalence (p + r) i j))) x) ∙ wedge-reads p r i j _
