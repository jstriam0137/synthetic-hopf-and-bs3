{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CartesianSlotAmbient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Continuation.CartesianFirstSlotAmbient as Head
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.StaircaseSphericalTailInduction as Ind
import HopfInvariantOne.Continuation.StaircaseTailInclusion as Tail

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where
  private
    module L = Layers.At F G f g
    module S = L.L.S
    module V = L.L.V
    module Q = Slot.At F G f g
    enter : (n i j : ℕ) → Q.layer n (suc i) j →∙ Q.layer (suc n) i j
    enter = Tail.At.Tail.enter L.grid

  vertex : (p n i j : ℕ) → F (Slot.advance p i) ⋀∙ G (suc (n + j)) →∙ S.Stair (p + suc n) i j
  vertex zero n i j = S.first (suc n) i j
  vertex (suc p) n i j = S.tail (p + suc n) i j ∘∙ vertex p n (suc i) j

  via : (p n i j : ℕ) → F (Slot.advance p i) ⋀∙ G (suc (n + j)) →∙ Q.layer (p + suc n) i j
  via p n i j = PointedArrow.quotient (V.step (p + suc n) i j) ∘∙ vertex p n i j

  module With (R : AbGroup ℓ-zero) (d : ℕ) where
    private
      module D = Ind.At.With F G f g R d
      module H = Exact.Functor R (suc d)
      pull : {X Y : Pointed₀} → X →∙ Y → coHomRed (suc d) R Y → coHomRed (suc d) R X
      pull = coHomFun∙ {G = R} (suc d)
      qs : (p n i j : ℕ) → F (Slot.advance p i) ⋀∙ G (suc (n + j)) →∙ Q.CF (Slot.advance p i) ⋀∙ Q.CG (suc (n + j))
      qs p n i j = PointedArrow.quotient (f (Slot.advance p i)) ⋀→∙ PointedArrow.quotient (g (suc (n + j)))
    abstract
      reads : (p n i j : ℕ) (z : coHomRed (suc d) R (Q.layer (p + suc n) i j)) →
        pull (qs p n i j) (pull (Q.raw p (suc n) i j) z) ≡ pull (via p n i j) z
      reads zero n i j z = Head.At.With.reads F G f g n i j R (suc d) z
      reads (suc p) n i j z = cong (pull (qs (suc p) n i j)) (D.Step.through-tail p (suc n) i j z)
        ∙ reads p n (suc i) j (pull inc z)
        ∙ H.compose prev inc z
        ∙ H.homotopy (inc ∘∙ prev) (via (suc p) n i j) (λ _ → refl) z
        where
        inc : Q.layer (p + suc n) (suc i) j →∙ Q.layer (suc (p + suc n)) i j
        inc = enter (p + suc n) i j
        prev : F (Slot.advance p (suc i)) ⋀∙ G (suc (n + j)) →∙ Q.layer (p + suc n) (suc i) j
        prev = via p n (suc i) j
