{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeVerticalTensorAmbient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation as Mixed
import HopfInvariantOne.Serre.MixedFiberCores as Core
import HopfInvariantOne.Continuation.NativeVerticalTensorChart as Chart
import HopfInvariantOne.Continuation.NativeVerticalTensorEvaluation as Tensor

module Regrade (p q : ℕ) where
  private
    t = (2 + p) + suc q
    n = (2 + p) + q
    s = p + (3 + q)
    H : Pointed₀ → ℕ → Type₀
    H A d = coHomRed (2 + d) ℤ/2 A
    e = +-suc (2 + p) q
    f : t ≡ s
    f = Mixed.At.degree p (suc q) (Unit , tt) (Unit , tt)
  cast : (A : Pointed₀) → H A (suc n) → H A s
  cast A z = subst (H A) f (subst (H A) (sym e) z)
  natural : {A B : Pointed₀} (h : A →∙ B) (z : H B (suc n)) →
    cast A (coHomFun∙ (3 + n) h z) ≡ coHomFun∙ (2 + s) h (cast B z)
  natural {A} {B} h z = cong (subst (H A) f)
    (substCommSlice (H B) (H A) (λ i → coHomFun∙ (2 + i) h) (sym e) z)
    ∙ substCommSlice (H B) (H A) (λ i → coHomFun∙ (2 + i) h) f (subst (H B) (sym e) z)

module At (X Y : Pointed₀) {B : Type₀} (g : typ Y → B) where
  private
    module C = Chart.At X Y g
    module N = Core.Vertical X Y g
    axis = idfun∙ X ⋀→∙ C.G.quotient
  abstract
    quotient : (d : ℕ) (u : coHomRed d ℤ/2 C.C.Cofiber) →
      coHomFun∙ d axis (coHomFun∙ d C.into u) ≡ coHomFun∙ d C.C.quotient u
    quotient d = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ST.∣_∣₂ (⋀→∙Homogeneous≡ (isHomogeneousEM d) (λ x b → refl))
  module In (p q : ℕ) where
    private
      module T = Tensor.At X Y g p q
      module R = Regrade p q
      d = 3 + ((2 + p) + q)
      d′ = 2 + (p + (3 + q))
    reads : (u : coHomRed d ℤ/2 C.C.Cofiber) →
      coHomFun∙ d′ axis (T.tensor u) ≡ R.cast (X ⋀∙ N.B∙) (coHomFun∙ d C.C.quotient u)
    reads u = sym (R.natural axis (coHomFun∙ d C.into u)) ∙ cong (R.cast (X ⋀∙ N.B∙)) (quotient d u)
