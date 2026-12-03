{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseLeftIncomingTail where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.StaircaseSphericalTailInduction as Ind
import HopfInvariantOne.Continuation.StaircaseTailInclusion as Tail

jump : (p i : ℕ) → Slot.advance (suc p) i ≡ suc (Slot.advance p i)
jump zero i = refl
jump (suc p) i = jump p (suc i)

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (R : AbGroup ℓ-zero) (d : ℕ) where
  private
    module Q = Slot.At F G f g using (CF; CG; raw; layer)
    module D = Ind.At.With F G f g R (suc d) using (upper)
    module B = Ind.At.With F G f g R d using (module Step)
    module L = Layers.At F G f g using (grid)
    enter = Tail.At.Tail.enter L.grid
    value : (r j k : ℕ) → Type₀
    value r j k = coHomRed (suc d) R (Q.CF k ⋀∙ Q.CG (r + j))
    pull : {X Y : Pointed₀} → X →∙ Y → coHomRed (suc d) R Y → coHomRed (suc d) R X
    pull = coHomFun∙ (suc d)
  abstract
    reads : (p r i j : ℕ) (z : coHomRed (suc d) R (Q.layer (suc (p + r)) i j)) →
      subst (value r j) (jump p i) (pull (Q.raw (suc p) r i j) z) ≡
      pull (Q.raw 1 r (Slot.advance p i) j) (D.upper p r i j z)
    reads zero r i j z = transportRefl _
    reads (suc p) r i j z = cong (subst (value r j) (jump p (suc i))) (B.Step.through-tail (suc p) r i j z)
      ∙ reads p r (suc i) j (pull (enter (suc (p + r)) i j) z)
