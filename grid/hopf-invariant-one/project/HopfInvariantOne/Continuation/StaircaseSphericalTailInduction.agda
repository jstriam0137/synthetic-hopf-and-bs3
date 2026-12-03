{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseSphericalTailInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.StaircaseTailInclusion as Tail
import HopfInvariantOne.Continuation.StaircaseTailDifferential as Diff

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i) (g : (j : ℕ) → G (suc j) →∙ G j) where
  private module Q = Slot.At F G f g using (CF; CG; layer; wedge; raw)
  private module L = Layers.At F G f g using (grid; module L)
  private module V = L.L.V using (step)
  private
    module Face (n i j : ℕ) = Tail.At.On L.grid n i j using (child; child-e; full; head; forward; module P)
    enter = Tail.At.Tail.enter L.grid

  module With (R : AbGroup ℓ-zero) (d : ℕ) where
    private
      module H = Exact.Functor R (suc d) using (compose; homotopy)
      pull : {X Y : Pointed₀} → X →∙ Y → coHomRed (suc d) R Y → coHomRed (suc d) R X
      pull = coHomFun∙ {G = R} (suc d)
    module D (n i j : ℕ) = Complex.Differential (V.step (suc n) i j) (V.step n i j) R d using (differential)
    -- Restrict an incoming layer while deleting the first p vertices.
    upper : (p r i j : ℕ) → coHomRed d R (Q.layer (suc (p + r)) i j) → coHomRed d R (Q.layer (suc r) (Slot.advance p i) j)
    upper zero r i j z = z
    upper (suc p) r i j z = upper p r (suc i) j (coHomFun∙ d (enter (suc (p + r)) i j) z)
    module Step (p r i j : ℕ) where
      private
        module K = Face (p + r) i j
        back = ≃∙map (invEquiv∙ K.full)
        sub = ≃∙map (invEquiv∙ K.child-e)
        m = enter (p + r) i j
        w = Q.wedge p r (suc i) j
        s = Q.raw p r (suc i) j
        r′ = Q.raw (suc p) r i j
        back-entry : (x : typ K.child) → back .fst (inr x) ≡ m .fst (sub .fst x)
        back-entry x = sym (cong (back .fst) (K.forward (sub .fst x) ∙ (λ i → inr (≃∙→ret/sec∙ K.child-e .snd i .fst x))))
          ∙ (λ i → ≃∙→ret/sec∙ K.full .fst i .fst (m .fst (sub .fst x)))
      abstract
        through-tail : (z : coHomRed (suc d) R (Q.layer (suc (p + r)) i j)) →
          pull r′ z ≡ pull s (pull m z)
        through-tail z = H.homotopy r′ (m ∘∙ s) (λ x → back-entry (w .fst x)) z ∙ sym (H.compose s m z)
    abstract
      head-reduction : (p r i j : ℕ) (z : coHomRed d R (Q.layer (suc (p + r)) i j)) →
        pull (Q.raw p r i j) (D.differential (p + r) i j .fst z) ≡
        pull (Q.raw 0 r (Slot.advance p i) j) (D.differential r (Slot.advance p i) j .fst (upper p r i j z))
      head-reduction zero r i j z = refl
      head-reduction (suc p) r i j z = Step.through-tail p r i j (D.differential (suc (p + r)) i j .fst z)
        ∙ cong (pull (Q.raw p r (suc i) j)) (Diff.At.With.differential L.grid R d (p + r) i j z)
        ∙ head-reduction p r (suc i) j (coHomFun∙ d (enter (suc (p + r)) i j) z)
