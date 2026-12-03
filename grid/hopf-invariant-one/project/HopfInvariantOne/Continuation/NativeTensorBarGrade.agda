{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.NativeTensorBarGrade where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice; substComposite)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; isSetℕ)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation as Mixed
import HopfInvariantOne.Continuation.NativeVerticalTensorAmbient as Tensor

module At {A B : Pointed₀} (f : A →∙ B) (p q k : ℕ) where
  private
    H : Pointed₀ → ℕ → Type₀
    H X d = coHomRed d ℤ/2 X
    n = (2 + p) + q
    s = p + (3 + q)
    a = cong (2 +_) (sym (+-suc (2 + p) q))
    b = cong (2 +_) (Mixed.At.degree p (suc q) (Unit , tt) (Unit , tt))
    module T = Tensor.Regrade p q
  abstract
    pull : (u : H B k) (to-native : k ≡ 3 + n) (to-product : k ≡ 2 + s) →
      T.cast A (coHomFun∙ (3 + n) f (subst (H B) to-native u)) ≡
      subst (H A) to-product (coHomFun∙ k f u)
    pull u e h = cong (subst (H A) b) (cong (subst (H A) a)
      (sym (substCommSlice (H B) (H A) (λ d → coHomFun∙ d f) e u))
      ∙ sym (substComposite (H A) e a (coHomFun∙ k f u)))
      ∙ sym (substComposite (H A) (e ∙ a) b (coHomFun∙ k f u))
      ∙ cong (λ j → subst (H A) j (coHomFun∙ k f u)) (isSetℕ k (2 + s) ((e ∙ a) ∙ b) h)
