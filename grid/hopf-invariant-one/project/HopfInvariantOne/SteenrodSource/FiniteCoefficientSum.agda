{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.FiniteCoefficientSum where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.AdditiveMaps using (bounded-cases)

-- Finite sum proofs use only the actual EM addition paths. The summands
-- are not assumed to be a set, and no truncation of their equality occurs.
module FixedDegree (d : ℕ) where
  private
    A = EM ℤ/2 d
    plus : A → A → A
    plus = _+ₖ_ {G = ℤ/2} {n = d}
    z : A
    z = 0ₖ d

  abstract
    sum-zero-helper : (N : ℕ) (f : (j : ℕ) → j ≤ N → A) (K : ℕ) (p : K ≤ N)
      → ((j : ℕ) → j ≤ K → (q : j ≤ N) → f j q ≡ z)
      → sum-helper≤ N f plus K p ≡ z
    sum-zero-helper N f zero p zeros = zeros 0 (0 , refl) p
    sum-zero-helper N f (suc K) p zeros =
      cong₂ plus
        (sum-zero-helper N f K (≤-trans (1 , refl) p)
          (λ j q r → zeros j (≤-trans q (1 , refl)) r))
        (zeros (suc K) (0 , refl) p)
      ∙ rUnitₖ d z

    sum-single-helper : (N : ℕ) (f : (j : ℕ) → j ≤ N → A) (K : ℕ) (p : K ≤ N)
      (j : ℕ) → j ≤ K → (q : j ≤ N)
      → ((k : ℕ) (r : k ≤ N) → ¬ (k ≡ j) → f k r ≡ z)
      → sum-helper≤ N f plus K p ≡ f j q
    sum-single-helper N f zero p = bounded-cases 0
      (λ j _ → (q : j ≤ N)
        → ((k : ℕ) (r : k ≤ N) → ¬ (k ≡ j) → f k r ≡ z)
        → sum-helper≤ N f plus 0 p ≡ f j q)
      (λ j q less → Empty.rec (¬-<-zero less))
      (λ _ q _ → cong (f 0) (isProp≤ p q))
    sum-single-helper N f (suc K) p = bounded-cases (suc K)
      (λ j _ → (q : j ≤ N)
        → ((k : ℕ) (r : k ≤ N) → ¬ (k ≡ j) → f k r ≡ z)
        → sum-helper≤ N f plus (suc K) p ≡ f j q)
      (λ j q less qN off →
        cong₂ plus
          (sum-single-helper N f K (≤-trans (1 , refl) p) j (pred-≤-pred less) qN off)
          (off (suc K) p (λ eq → <→≢ less (sym eq)))
        ∙ rUnitₖ d (f j qN))
      (λ _ qN off →
        cong₂ plus
          (sum-zero-helper N f K (≤-trans (1 , refl) p)
            (λ j q r → off j r (<→≢ (suc-≤-suc q))))
          (cong (f (suc K)) (isProp≤ p qN))
        ∙ lUnitₖ d (f (suc K) qN))

    sum-single : (N : ℕ) (f : (j : ℕ) → j ≤ N → A) (j : ℕ) (p : j ≤ N)
      → ((k : ℕ) (q : k ≤ N) → ¬ (k ≡ j) → f k q ≡ z)
      → sum≤ N f plus ≡ f j p
    sum-single N f j p = sum-single-helper N f N (0 , refl) j p p
