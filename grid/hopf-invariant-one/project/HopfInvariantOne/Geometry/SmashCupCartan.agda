{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCupCartan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_; Dichotomyℕ)
open import Cubical.Data.Sum using (inl) renaming (inr to greater)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.EMHomotopySupport as EM
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul; mul-zero-right; mul-zero-left)
open import HopfInvariantOne.SteenrodSource.CartanSquares using (cartan-summand-degree; cartan-term; Sq⁺-Cartan)
open import HopfInvariantOne.SteenrodSource.WordIdentityDescent using (sumBelowₖ)

private
  K : ℕ → Pointed₀
  K = EM∙ ℤ/2
  curried : (n m : ℕ) → K n →∙ (K m →∙ K (n + m) ∙)
  curried n m .fst x = mul n m x , mul-zero-right n m x
  curried n m .snd = →∙Homogeneous≡ (isHomogeneousEM (n + m)) (funExt (mul-zero-left n m))

cup : (n m : ℕ) → K n ⋀∙ K m →∙ K (n + m)
cup n m = Smash.uncurry (curried n m)

module Operation (n m i : ℕ) where
  private
    A = K n ⋀∙ K m
    k = (n + m) + i
    z : A →∙ K k
    z = const∙ A (K k)
    add : (A →∙ K k) → (A →∙ K k) → A →∙ K k
    add f g .fst a = _+ₖ_ {G = ℤ/2} {n = k} (f .fst a) (g .fst a)
    add f g .snd = cong₂ (_+ₖ_ {G = ℤ/2} {n = k}) (f .snd) (g .snd) ∙ rUnitₖ k (0ₖ k)
  summand : (j : ℕ) → j ≤ i → A →∙ K k
  summand j bound = EM.Support.degree-map ℤ/2 (cartan-summand-degree n m i j bound)
    ∘∙ (cup (n + (i ∸ j)) (m + j) ∘∙ (Sq⁺∙ n (i ∸ j) ⋀→∙ Sq⁺∙ m j))
  term : ℕ → A →∙ K k
  term j with Dichotomyℕ j i
  ... | inl p = summand j p
  ... | greater _ = z
  sum : ℕ → A →∙ K k
  sum zero = z
  sum (suc count) = add (term count) (sum count)

  private
    term-at : (x : EM ℤ/2 n) (y : EM ℤ/2 m) (j : ℕ) →
      term j .fst (inr (x , y)) ≡ cartan-term n m i x y j
    term-at x y j with Dichotomyℕ j i
    ... | inl p = refl
    ... | greater _ = refl
    sum-at : (x : EM ℤ/2 n) (y : EM ℤ/2 m) (c : ℕ) → sum c .fst (inr (x , y)) ≡ sumBelowₖ k c (cartan-term n m i x y)
    sum-at x y zero = refl
    sum-at x y (suc c) = cong₂ (_+ₖ_ {G = ℤ/2} {n = k}) (term-at x y c) (sum-at x y c)
  abstract
    cartan : Sq⁺∙ (n + m) i ∘∙ cup n m ≡ sum (suc i)
    cartan = ⋀→∙Homogeneous≡ (isHomogeneousEM k) λ x y → Sq⁺-Cartan n m i x y ∙ sym (sum-at x y (suc i))
