{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreUnitLayers where

-- Ignore a Moore pair whenever its incidence is invertible on the
-- coefficients. For a retained pair, quotient out the preceding terms.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn using (S₊; ptSn)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import StemSeven.PairCollapse using (inc; pair; collapse)
open import StemSeven.MiddleOrder using (Degree)
open import StemSeven.TorsionTransfer using (Inverse)
open import FibreCohomology using (Acyclic; pull; constant)
open import LoopDetection using (Killed)
open import PrimeCofibreTransfer using (Comparison)
import CofibreAcyclic
import MooreUnitCoefficients as Coeff
import MooreOrientation
import MooreCyclic

Trivial : ℕ → Type₀ → Type₁
Trivial p X = (A : AbGroup ℓ-zero) → Killed p (AbGroup→Group A) →
  (m : ℕ) → Acyclic X A m

DegreeOf : (n : ℕ) → (S₊ (suc n) → S₊ (suc n)) → ℕ → Type₀
DegreeOf n f d = T.∥ Σ[ q ∈ f (ptSn (suc n)) ≡ ptSn (suc n) ] Degree n (f , q) d ∥₁

module By (p : ℕ) where
  abstract
    combine : {X Y Z : Type₀} (f : X → Y) (g : Y → Z) →
      Comparison p f → Comparison p g → Comparison p (g ∘ f)
    combine f g h j A a m = snd (compEquiv (pull g (EM A m) , j A a m) (pull f (EM A m) , h A a m))

    ascend : {X Y : Type₀} (f : X → Y) → Comparison p f → Trivial p X → Trivial p Y
    ascend {X} {Y} f h t A a m = lCancelIsEquiv (pull f (EM A m)) (constant Y (EM A m))
      (t A a m) (h A a m)

    change : {X Y : Type₀} (e : X ≃ Y) → Comparison p (fst e)
    change e A a m = isoToIsEquiv (iso (pull (fst e) (EM A m)) (pull (invEq e) (EM A m))
      (λ v → funExt λ x → cong v (retEq e x)) (λ v → funExt λ y → cong v (secEq e y)))

    moore : (n k : ℕ) (g : S₊ (2 + n) → S₊ (2 + n)) →
      DegreeOf (suc n) g k → Inverse p k → Trivial p (P.cofib g)
    moore n k g d i A a m = T.rec (isPropIsEquiv _) (λ { (q , t) →
      Coeff.At.acyclic n p k i (g , q) t A a m }) d

module Pair (n k : ℕ) {X : Type₀} (u : S₊ (4 + n) → X) (v : S₊ (5 + n) → P.cofib u)
  (d : DegreeOf (4 + n) (collapse ∘ v) (suc k)) where
  Y = P.cofib v
  f = inc v ∘ inc u
  module M = MooreCyclic.Model (3 + n) (suc k)

  abstract
    unit : (p : ℕ) → Inverse p (suc k) → Comparison p f
    unit p i A a m = CofibreAcyclic.Along.restrict f A m
      (subst (λ Z → Acyclic Z A (suc m)) (sym (ua (pair u v)))
        (By.moore p (3 + n) (suc k) (collapse ∘ v) d i A a (suc m)))

    erase : (p : ℕ) → Inverse p (suc k) → Trivial p X → Trivial p Y
    erase p i = By.ascend p f (unit p i)

    orient : T.∥ P.cofib f ≃ typ M.Y ∥₁
    orient = T.rec T.squash₁ (λ { (q , t) → T.map2 (λ e h →
        compEquiv (pair u v) (compEquiv e (invEquiv h)))
        (MooreOrientation.At.orient (4 + n) k (collapse ∘ v , q) t)
        (MooreOrientation.At.orient (4 + n) k M.g M.mark) }) d

    retain : (p : ℕ) → Trivial p X →
      T.∥ Σ[ q ∈ (Y → typ M.Y) ] Comparison p q ∥₁
    retain p h = T.map (λ e → fst e ∘ P.inr ,
      By.combine p (inc f) (fst e) (λ A a m →
        CofibreAcyclic.Along.Maps.collapse f (EM A m) (h A a m)) (By.change p e)) orient
