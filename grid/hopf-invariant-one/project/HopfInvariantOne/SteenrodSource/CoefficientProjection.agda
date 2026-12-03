{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.CoefficientLinear

open import HopfInvariantOne.SteenrodSource.CupArithmetic

open PlusBis

last-shift-one : (n : ℕ) (e : EM ℤ/2 1) (v : EM ℤ/2 ˣ n)
  → lastˣ (EM ℤ/2) (suc n) (shift-one n e v)
    ≡ mul 1 n e (lastˣ (EM ℤ/2) n v)
last-shift-one zero e v = refl
last-shift-one (suc n) e v = refl

private
  shift-at-distance : (d m : ℕ) (e : EM ℤ/2 1) (v : EM ℤ/2 ˣ (d + m))
    → projˣ (EM ℤ/2) (suc (d + m)) (suc m) (d , +-suc d m)
        (shift-one (d + m) e v)
      ≡ mul 1 m e (projˣ (EM ℤ/2) (d + m) m (d , refl) v)
  shift-at-distance zero m e v =
    transportRefl (lastˣ (EM ℤ/2) (suc m) (shift-one m e v))
    ∙ last-shift-one m e v
    ∙ cong (mul 1 m e) (sym (transportRefl (lastˣ (EM ℤ/2) m v)))
  shift-at-distance (suc d) m e (v , a) =
    cong (λ p → projˣ (EM ℤ/2) (suc (d + m)) (suc m) p (shift-one (d + m) e v))
      (isProp≤ _ (d , +-suc d m))
    ∙ shift-at-distance d m e v

abstract
  projection-shift-one : (n m : ℕ) (p : m ≤ n) (e : EM ℤ/2 1) (v : EM ℤ/2 ˣ n)
    → projˣ (EM ℤ/2) (suc n) (suc m) (suc-≤-suc p) (shift-one n e v)
      ≡ mul 1 m e (projˣ (EM ℤ/2) n m p v)
  projection-shift-one n m (d , q) e v =
    J (λ n q → (v : EM ℤ/2 ˣ n)
        → projˣ (EM ℤ/2) (suc n) (suc m) (suc-≤-suc (d , q)) (shift-one n e v)
          ≡ mul 1 m e (projˣ (EM ℤ/2) n m (d , q) v))
      (λ v → cong (λ p → projˣ (EM ℤ/2) (suc (d + m)) (suc m) p (shift-one (d + m) e v))
          (isProp≤ _ (d , +-suc d m))
        ∙ shift-at-distance d m e v) q v

  projection-raise-total : (n m : ℕ) (p : m ≤ n) (v : EM ℤ/2 ˣ n)
    → projˣ (EM ℤ/2) (suc n) m (≤-trans p (1 , refl)) (raise-total n v)
      ≡ projˣ (EM ℤ/2) n m p v
  projection-raise-total n m (d , q) v =
    cong (λ p → projˣ (EM ℤ/2) (suc n) m p (raise-total n v))
      (isProp≤ _ (suc d , cong suc q))
    ∙ cong (λ p → projˣ (EM ℤ/2) n m p v) (isProp≤ _ (d , q))
