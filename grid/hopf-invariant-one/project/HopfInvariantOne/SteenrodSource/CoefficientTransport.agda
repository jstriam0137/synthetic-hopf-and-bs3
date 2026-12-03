{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.CoefficientHorner

abstract
  decode-injective : (n : ℕ) (v w : EM ℤ/2 ˣ n)
    → ((t : EM ℤ/2 1) → decode n v t ≡ decode n w t) → v ≡ w
  decode-injective n v w equality =
    sym (Iso.sec (RP→EM-ℤ/2-CharacIso n) v)
    ∙ cong (Iso.fun (RP→EM-ℤ/2-CharacIso n))
        (funExt λ t → sym (decode-source n v t) ∙ equality t ∙ decode-source n w t)
    ∙ Iso.sec (RP→EM-ℤ/2-CharacIso n) w

  decode-degree : {n m : ℕ} (p : n ≡ m) (v : EM ℤ/2 ˣ n) (t : EM ℤ/2 1)
    → decode m (subst (EM ℤ/2 ˣ_) p v) t ≡ subst (EM ℤ/2) p (decode n v t)
  decode-degree {n} = J
    (λ m p → (v : EM ℤ/2 ˣ n) (t : EM ℤ/2 1)
      → decode m (subst (EM ℤ/2 ˣ_) p v) t ≡ subst (EM ℤ/2) p (decode n v t))
    (λ v t → cong (λ z → decode n z t) (transportRefl v) ∙ sym (transportRefl (decode n v t)))

  projection-degree : {n m : ℕ} (p : n ≡ m) (j : ℕ)
    (q : j ≤ n) (r : j ≤ m) (v : EM ℤ/2 ˣ n)
    → projˣ (EM ℤ/2) m j r (subst (EM ℤ/2 ˣ_) p v)
      ≡ projˣ (EM ℤ/2) n j q v
  projection-degree {n} = J
    (λ m p → (j : ℕ) (q : j ≤ n) (r : j ≤ m) (v : EM ℤ/2 ˣ n)
      → projˣ (EM ℤ/2) m j r (subst (EM ℤ/2 ˣ_) p v)
        ≡ projˣ (EM ℤ/2) n j q v)
    (λ j q r v → cong (projˣ (EM ℤ/2) n j r) (transportRefl v)
      ∙ cong (λ s → projˣ (EM ℤ/2) n j s v) (isProp≤ r q))
