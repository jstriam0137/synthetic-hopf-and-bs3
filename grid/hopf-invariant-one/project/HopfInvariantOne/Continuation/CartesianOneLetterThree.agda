{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CartesianOneLetterThree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; +-zero; +-suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.CartesianSlotAmbient as Ambient
import HopfInvariantOne.Continuation.ComputableSlotAgreement as Computable

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where
  private
    module S = Slot.At F G f g
    module A = Ambient.At F G f g
    qs = PointedArrow.quotient (f 3) ⋀→∙ PointedArrow.quotient (g 1)

  abstract
    one : S.one 3 ≡ S.raw 3 1 0 0
    one = sym (Computable.At.agrees F G f g 3)
    reads : (R : AbGroup ℓ-zero) (d : ℕ) (z : coHomRed (suc d) R (S.layer 4 0 0)) →
      coHomFun∙ (suc d) qs (coHomFun∙ (suc d) (S.one 3) z) ≡ coHomFun∙ (suc d) (A.via 3 0 0 0) z
    reads R d z = cong (λ (h : S.CF 3 ⋀∙ S.CG 1 →∙ S.layer 4 0 0) → coHomFun∙ {G = R} (suc d) qs (coHomFun∙ {G = R} (suc d) h z)) one
      ∙ A.With.reads R d 3 0 0 0 z
