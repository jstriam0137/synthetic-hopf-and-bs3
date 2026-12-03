{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.WhiteheadIntervalLoops where

-- Every comparable Whitehead-cover fiber is equivalent to a literal
-- loop space, including long intervals, not just adjacent stages.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv.Fiberwise using (fibers-total)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Functions.Fibration using (fiberCong)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
import Cubical.HITs.Truncation as T
import HopfInvariantOne.Serre.WhiteheadLowering as Lowering

homogeneous-from-loop-iso : {ℓ : Level} (A B : Pointed ℓ)
  → Iso (typ A) (typ (Ω B)) → isHomogeneous A
homogeneous-from-loop-iso A B e = subst isHomogeneous
  (sym (ua∙ (isoToEquiv e) refl))
  (isHomogeneousPath (typ B) (Iso.fun e (pt A)))

module Construction {ℓ : Level} (A : Pointed ℓ) (n m : ℕ) (bound : n ≤ m) where
  module L = Lowering.Construction A
  Interval = fiber∙ (L.lower n m bound)
  TruncFiber = fiber∙ (L.truncation n m bound)

  interval-loop-iso : Iso (typ Interval) (typ (Ω TruncFiber))
  interval-loop-iso = compIso
    (fibers-total {A = typ A}
      (λ a → T.∣_∣ₕ {n = suc m} a ≡ T.∣ pt A ∣ₕ)
      (λ a → T.∣_∣ₕ {n = suc n} a ≡ T.∣ pt A ∣ₕ)
      (λ a → cong (L.truncation n m bound .fst)) {xv = pt (L.W.Cover n)})
    (pathToIso (fiberCong (L.truncation n m bound .fst) {a₀ = pt (L.W.truncated m)} {a₁ = pt (L.W.truncated m)} refl))

  interval-homogeneous : isHomogeneous Interval
  interval-homogeneous = homogeneous-from-loop-iso Interval TruncFiber interval-loop-iso
