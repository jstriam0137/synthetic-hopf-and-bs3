{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseSlantHeadInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.NaturalStaircaseSmashLayers as Layers
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.SphericalSlantPullback as Slant
import HopfInvariantOne.Continuation.StaircaseSphericalTailInduction as Ind
import HopfInvariantOne.Continuation.StaircaseLeftIncomingTail as Next

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (a q : ℕ) where
  private module S = Slot.At F G f g using (CF; CG; raw; layer)
  module Along (v : S₊∙ q →∙ S.CG 1) where
    d = suc a
    m = d + q
    private module L = Layers.At F G f g using (module L)
    private module I = Ind.At.With F G f g ℤ/2 m using (module D; head-reduction; upper)
    private module T = Next.At F G f g ℤ/2 (a + q) using (reads)
    private
      δ = L.L.V.step
      high : (n i : ℕ) → coHomRed m ℤ/2 (S.layer (suc n) i 0) → coHomRed (suc m) ℤ/2 (S.layer n i 0)
      high n i = I.D.differential n i 0 .fst
      low : (i : ℕ) → coHomRed d ℤ/2 (S.CF (suc i)) → coHomRed (suc d) ℤ/2 (S.CF i)
      low i = Complex.Differential.differential (f (suc i)) (f i) ℤ/2 d .fst
      pull : {X Y : Pointed₀} (j : ℕ) → X →∙ Y → coHomRed j ℤ/2 Y → coHomRed j ℤ/2 X
      pull j = coHomFun∙ j
      sl : (i j : ℕ) → coHomRed (j + q) ℤ/2 (S.CF i ⋀∙ S.CG 1) → coHomRed j ℤ/2 (S.CF i)
      sl i j = Slant.At.Along.slant (S.CF i) j q v
      val : ℕ → Type₀
      val i = coHomRed m ℤ/2 (S.CF i ⋀∙ S.CG 1)
    Head : Type₀
    Head = (i : ℕ) (z : coHomRed m ℤ/2 (S.layer 2 i 0)) →
      sl i (suc d) (pull (suc m) (S.raw 0 1 i 0) (high 1 i z)) ≡
      low i (sl (suc i) d (pull m (S.raw 1 1 i 0) z))
    abstract
      extends : Head → (p i : ℕ) (z : coHomRed m ℤ/2 (S.layer (suc (p + 1)) i 0)) →
        let k = Slot.advance p i in
        sl k (suc d) (pull (suc m) (S.raw p 1 i 0) (high (p + 1) i z)) ≡
        low k (sl (suc k) d (subst val (Next.jump p i) (pull m (S.raw (suc p) 1 i 0) z)))
      extends h p i z = cong (sl (Slot.advance p i) (suc d)) (I.head-reduction p 1 i 0 z)
        ∙ h (Slot.advance p i) (I.upper p 1 i 0 z)
        ∙ cong (λ z → low (Slot.advance p i) (sl (suc (Slot.advance p i)) d z)) (sym (T.reads p 1 i 0 z))
