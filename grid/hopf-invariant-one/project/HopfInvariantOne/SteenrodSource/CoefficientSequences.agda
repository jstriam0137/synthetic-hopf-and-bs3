{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientSequences where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Cohomology.EilenbergMacLane.Base using (subst-EM-0ₖ)
open import HopfInvariantOne.SteenrodSource.Cubical.Data.FinData.DepFinVec
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.BasicLaws
open import HopfInvariantOne.SteenrodSource.CoefficientAlgebra using (projection-presentation; transport-addition)
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.CoefficientProjection

abstract
  coefficient : (n : ℕ) → EM ℤ/2 ˣ n → (k : ℕ) → EM ℤ/2 k
  coefficient n v = Iso.inv (ΠDepFinVec≅× n (EM∙ ℤ/2)) v .fst

  coefficient-below : (n : ℕ) (v : EM ℤ/2 ˣ n) (k : ℕ) (p : k ≤ n)
    → coefficient n v k ≡ projˣ (EM ℤ/2) n k p v
  coefficient-below n v k p =
    sym (projection-presentation (EM∙ ℤ/2) n k p (Iso.inv (ΠDepFinVec≅× n (EM∙ ℤ/2)) v))
    ∙ cong (projˣ (EM ℤ/2) n k p) (Iso.sec (ΠDepFinVec≅× n (EM∙ ℤ/2)) v)

  coefficient-above : (n : ℕ) (v : EM ℤ/2 ˣ n) (k : ℕ) → n < k
    → coefficient n v k ≡ 0ₖ k
  coefficient-above n v k (d , q) =
    sym (fromPathP (cong (coefficient n v) path))
    ∙ cong (subst (EM ℤ/2) path) (Iso.inv (ΠDepFinVec≅× n (EM∙ ℤ/2)) v .snd d)
    ∙ subst-EM-0ₖ path
    where
    path : suc (d + n) ≡ k
    path = sym (+-suc d n) ∙ q

  coefficient-last : (n : ℕ) (v : EM ℤ/2 ˣ n)
    → coefficient n v n ≡ lastˣ (EM ℤ/2) n v
  coefficient-last n v = coefficient-below n v n (0 , refl)
    ∙ projection-last (EM ℤ/2) n (0 , refl) v

  coefficient-index : (n : ℕ) (v : EM ℤ/2 ˣ n) {k l : ℕ} (p : k ≡ l)
    → coefficient n v l ≡ subst (EM ℤ/2) p (coefficient n v k)
  coefficient-index n v p = sym (fromPathP (cong (coefficient n v) p))

  coefficient-degree : {n m : ℕ} (p : n ≡ m) (v : EM ℤ/2 ˣ n) (k : ℕ)
    → coefficient m (subst (EM ℤ/2 ˣ_) p v) k ≡ coefficient n v k
  coefficient-degree {n} = J
    (λ m p → (v : EM ℤ/2 ˣ n) (k : ℕ)
      → coefficient m (subst (EM ℤ/2 ˣ_) p v) k ≡ coefficient n v k)
    (λ v k → cong (λ z → coefficient n z k) (transportRefl v))

last-add : (n : ℕ) (v w : EM ℤ/2 ˣ n)
  → lastˣ (EM ℤ/2) n (add-vector n v w)
    ≡ lastˣ (EM ℤ/2) n v +ₖ lastˣ (EM ℤ/2) n w
last-add zero v w = refl
last-add (suc n) v w = refl

projection-add : (n k : ℕ) (p : k ≤ n) (v w : EM ℤ/2 ˣ n)
  → projˣ (EM ℤ/2) n k p (add-vector n v w)
    ≡ projˣ (EM ℤ/2) n k p v +ₖ projˣ (EM ℤ/2) n k p w
projection-add n k (zero , p) v w = cong (subst (EM ℤ/2) (sym p)) (last-add n v w)
  ∙ transport-addition (sym p) (lastˣ (EM ℤ/2) n v) (lastˣ (EM ℤ/2) n w)
projection-add zero k (suc d , p) v w = Empty.rec (snotz p)
projection-add (suc n) k (suc d , p) (v , a) (w , b) = projection-add n k (d , cong predℕ p) v w

abstract
  coefficient-zero : (n k : ℕ) → coefficient n (zero-vector n) k ≡ 0ₖ k
  coefficient-zero n k with Dichotomyℕ k n
  ... | inl p = coefficient-below n (zero-vector n) k p ∙ projection-zero n k p
  ... | inr p = coefficient-above n (zero-vector n) k p

  coefficient-add : (n : ℕ) (v w : EM ℤ/2 ˣ n) (k : ℕ)
    → coefficient n (add-vector n v w) k ≡ coefficient n v k +ₖ coefficient n w k
  coefficient-add n v w k with Dichotomyℕ k n
  ... | inl p = coefficient-below n (add-vector n v w) k p
    ∙ projection-add n k p v w
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = k})
        (sym (coefficient-below n v k p)) (sym (coefficient-below n w k p))
  ... | inr p = coefficient-above n (add-vector n v w) k p
    ∙ sym (cong₂ (_+ₖ_ {G = ℤ/2} {n = k}) (coefficient-above n v k p) (coefficient-above n w k p)
      ∙ rUnitₖ k (0ₖ k))

  projection-low : (n k : ℕ) (p : k ≤ n) (v : EM ℤ/2 ˣ n) (a : EM ℤ/2 (suc n))
    → projˣ (EM ℤ/2) (suc n) k (≤-trans p (1 , refl)) (v , a) ≡ projˣ (EM ℤ/2) n k p v
  projection-low n k (d , q) v a =
    cong (λ p → projˣ (EM ℤ/2) (suc n) k p (v , a)) (isProp≤ _ (suc d , cong suc q))
    ∙ cong (λ p → projˣ (EM ℤ/2) n k p v) (isProp≤ _ (d , q))

  coefficient-raise : (n : ℕ) (v : EM ℤ/2 ˣ n) (k : ℕ)
    → coefficient (suc n) (raise-total n v) k ≡ coefficient n v k
  coefficient-raise n v k with Dichotomyℕ k n
  ... | inl p = coefficient-below (suc n) (raise-total n v) k (≤-trans p (1 , refl))
    ∙ projection-raise-total n k p v ∙ sym (coefficient-below n v k p)
  ... | inr p with Dichotomyℕ k (suc n)
  ...   | inl q = coefficient-index (suc n) (raise-total n v) (sym (≤-antisym q p))
    ∙ cong (subst (EM ℤ/2) (sym (≤-antisym q p))) (coefficient-last (suc n) (raise-total n v))
    ∙ subst-EM-0ₖ (sym (≤-antisym q p))
    ∙ sym (coefficient-above n v k p)
  ...   | inr q = coefficient-above (suc n) (raise-total n v) k q ∙ sym (coefficient-above n v k p)

last-constant : (n : ℕ) (a : EM ℤ/2 n) → lastˣ (EM ℤ/2) n (constant-vector n a) ≡ a
last-constant zero a = refl
last-constant (suc n) a = refl

abstract
  coefficient-constant-top : (n : ℕ) (a : EM ℤ/2 n)
    → coefficient n (constant-vector n a) n ≡ a
  coefficient-constant-top n a = coefficient-last n (constant-vector n a) ∙ last-constant n a

  coefficient-constant-below : (n : ℕ) (a : EM ℤ/2 n) (k : ℕ) → k < n
    → coefficient n (constant-vector n a) k ≡ 0ₖ k
  coefficient-constant-below zero a k p = Empty.rec (¬-<-zero p)
  coefficient-constant-below (suc n) a k p =
    coefficient-below (suc n) (constant-vector (suc n) a) k (≤-trans (pred-≤-pred p) (1 , refl))
    ∙ projection-low n k (pred-≤-pred p) (zero-vector n) a
    ∙ projection-zero n k (pred-≤-pred p)

  coefficient-constant-off : (n : ℕ) (a : EM ℤ/2 n) (k : ℕ) → ¬ (k ≡ n)
    → coefficient n (constant-vector n a) k ≡ 0ₖ k
  coefficient-constant-off n a k neq with k ≟ n
  ... | lt p = coefficient-constant-below n a k p
  ... | Trichotomy.eq p = Empty.rec (neq p)
  ... | gt p = coefficient-above n (constant-vector n a) k p

abstract
  coefficient-source : (n : ℕ) (v : EM ℤ/2 ˣ n) (k : ℕ)
    → coefficient n v k
      ≡ Iso.inv (ΠDepFinVec≅× n (EM∙ ℤ/2)) v .fst k
  coefficient-source n v k = refl

  sequence-presentation : (n : ℕ) (v : ΠDepFinVec (EM∙ ℤ/2) n) (k : ℕ)
    → coefficient n (Iso.fun (ΠDepFinVec≅× n (EM∙ ℤ/2)) v) k ≡ v .fst k
  sequence-presentation n v k = cong (λ z → z .fst k) (Iso.ret (ΠDepFinVec≅× n (EM∙ ℤ/2)) v)

  coefficient-ext : (n : ℕ) (v w : EM ℤ/2 ˣ n)
    → ((k : ℕ) → coefficient n v k ≡ coefficient n w k) → v ≡ w
  coefficient-ext n v w p = sym (Iso.sec (ΠDepFinVec≅× n (EM∙ ℤ/2)) v)
    ∙ cong (Iso.fun (ΠDepFinVec≅× n (EM∙ ℤ/2)))
        (toPathΠDepFinVec (EM∙ ℤ/2) n (λ k _ → p k))
    ∙ Iso.sec (ΠDepFinVec≅× n (EM∙ ℤ/2)) w
