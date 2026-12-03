{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.TopWeightSlant where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substComposite; substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Continuation.SphericalSlantPullback as Slant

module At {S X Y Z : Pointed₀} (l : S →∙ X) (slot : X ⋀∙ Y →∙ Z)
  (q : ℕ) (y : S₊∙ q →∙ Y) where
  private
    H : Pointed₀ → ℕ → Type₀
    H T d = coHomRed (suc d) ℤ/2 T
  at-weight : (n : ℕ) → H Z (n + q) → H S n
  at-weight n z = coHomFun∙ (suc n) l (Slant.At.Along.slant X (suc n) q y (coHomFun∙ (suc (n + q)) slot z))
  abstract
    align : {d n m : ℕ} (a : d ≡ n + q) (e : n ≡ m) (b : d ≡ m + q) (z : H Z d) →
      subst (H S) e (at-weight n (subst (H Z) a z)) ≡ at-weight m (subst (H Z) b z)
    align {d} {n} {m} a e b z = substCommSlice (λ n → H Z (n + q)) (H S) at-weight e (subst (H Z) a z)
      ∙ cong (at-weight m) (sym (substComposite (H Z) a (cong (_+ q) e) z)
        ∙ cong (λ j → subst (H Z) j z) (isSetℕ d (m + q) _ b))
