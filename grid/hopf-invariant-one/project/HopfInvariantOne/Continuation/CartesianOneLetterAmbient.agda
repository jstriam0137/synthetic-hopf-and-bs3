{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CartesianOneLetterAmbient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; +-zero; +-suc; isSetℕ)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.CartesianFirstSlotAmbient as Ambient
import HopfInvariantOne.Continuation.ComputableSlotAgreement as Computable

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where
  private
    module S = Slot.At F G f g
    module L = Layers.At F G f g
  abstract
    one : S.one 0 ≡ S.raw 0 1 0 0
    one = sym (Computable.At.agrees F G f g 0)
  private
    qs = PointedArrow.quotient (f 0) ⋀→∙ PointedArrow.quotient (g 1)
    via = PointedArrow.quotient (L.L.V.step 1 0 0) ∘∙ L.L.S.first 1 0 0
  reads : (R : AbGroup ℓ-zero) (d : ℕ) (z : coHomRed d R (S.layer 1 0 0)) →
    coHomFun∙ d qs (coHomFun∙ d (S.one 0) z) ≡ coHomFun∙ d via z
  reads R d z = cong (λ (h : S.CF 0 ⋀∙ S.CG 1 →∙ S.layer 1 0 0) → coHomFun∙ {G = R} d qs (coHomFun∙ {G = R} d h z)) one
    ∙ Ambient.At.With.reads F G f g 0 0 0 R d z
