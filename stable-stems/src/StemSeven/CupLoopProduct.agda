{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CupLoopProduct where

-- Left multiplication by a circle commutes with right multiplication
-- by a fixed class, including the change of basepoint on loops.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ; +-assoc)
open import Cubical.HITs.S1 using (base; loop)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import HopfInvariantOne.Geometry.EMCircleDetection using (circle-loop)
open import HopfInvariantOne.Geometry.CircleCupEquivalence using (circle-generator; cup-circle)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; circle-loop-natural)
open import HopfInvariantOne.SteenrodSource.CupArithmetic

right : (n : ℕ) → EM ℤ/2 6 → EM∙ ℤ/2 n →∙ EM∙ ℤ/2 (n + 6)
right n b = (λ x → mul n 6 x b) , mul-zero-left n 6 b

private
  a : (n : ℕ) (x : EM ℤ/2 1) (y : EM ℤ/2 n) (b : EM ℤ/2 6) →
    mul 1 (n + 6) x (mul n 6 y b) ≡ mul (suc n) 6 (mul 1 n x y) b
  a n x y b = sym (degree-loop _ (+-assoc 1 n 6) _)
    ∙ fromPathP (mul-assoc 1 n 6 x y b)

abstract
  loop-right : (n : ℕ) (y : EM ℤ/2 n) (b : EM ℤ/2 6) →
    cup-loop (n + 6) (mul n 6 y b) ≡ fst (Ω→ (right (suc n) b)) (cup-loop n y)
  loop-right n y b = cong circle-loop
    (→∙Homogeneous≡ (isHomogeneousEM (suc (n + 6)))
      (funExt λ s → a n (fst circle-generator s) y b))
    ∙ circle-loop-natural (right (suc n) b) (cup-circle n y)

  loop-filler : {Y : Type₀} {u v : Y} (r : v ≡ u) (p : u ≡ u) (q : v ≡ v)
    → p ≡ sym r ∙∙ q ∙∙ r → PathP (λ j → r (~ j) ≡ r (~ j)) p q
  loop-filler r p q e = _◁_ {A = λ j → r (~ j) ≡ r (~ j)} e
    (λ j → doubleCompPath-filler (sym r) q r (~ j))

