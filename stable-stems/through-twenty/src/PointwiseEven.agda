{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointwiseEven where

-- Odd squares of products of integral degree-two classes vanish
-- by specified homotopies, before passing to cohomology.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; pred-≤-pred; ≤-trans; ≤-sucℕ)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (subst-EM-0ₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-above)
open import HopfInvariantOne.SteenrodSource.CartanSquares using
  (Sq⁺-Cartan; cartan-term; cartan-term-below; cartan-summand-degree)
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul; mul-zero-left; mul-zero-right)
open import HopfInvariantOne.SteenrodSource.WordIdentityDescent using (sumBelowₖ)
import Cubical.Data.Empty
import PointwiseReduction
import SphereReductionDomain

E = EM ℤ/2

-- Cubical's parity predicate computes by two steps. In particular
-- Odd (2 + i) and Odd i have the same normal form.
open import Cubical.Data.Nat public using () renaming (isOddT to Odd)
open import Cubical.Data.Unit using (tt)

Even : (n : ℕ) → E n → Type
Even n x = (i : ℕ) → Odd i → Sq⁺ n i x ≡ 0ₖ (n + i)

private
  split : (i j : ℕ) → Odd i → j ≤ i → Odd (i ∸ j) ⊎ Odd j
  split i zero h p = inl h
  split i 1 h p = inr tt
  split zero (suc (suc j)) () p
  split 1 (suc (suc j)) h p = Cubical.Data.Empty.rec
    (Cubical.Data.Nat.Order.¬-<-zero (pred-≤-pred {m = suc j} {n = 0} p))
  split (suc (suc i)) (suc (suc j)) h p = split i j h (pred-≤-pred (pred-≤-pred p))

module I = SphereReductionDomain.At 1
abstract
  integral : (z : I.Z .fst) → Even 2 (fst I.s z)
  integral z zero ()
  integral z 1 _ i = fst (PointwiseReduction.At.reduction 1 i) z
  integral z 2 ()
  integral z (suc (suc (suc k))) _ = Sq⁺-above 2 (3 + k) (k , +-comm k 3) _

  product : (n m : ℕ) (x : E n) (y : E m) → Even n x → Even m y → Even (n + m) (mul n m x y)
  product n m x y a b i h = Sq⁺-Cartan n m i x y ∙ total (suc i) ≤-refl
    where
    term : ℕ → E ((n + m) + i)
    term = cartan-term n m i x y
    vanish : (j : ℕ) → Odd (i ∸ j) ⊎ Odd j →
      mul (n + (i ∸ j)) (m + j) (Sq⁺ n (i ∸ j) x) (Sq⁺ m j y) ≡ 0ₖ _
    vanish j (inl l) = cong (λ z → mul _ _ z (Sq⁺ m j y)) (a _ l) ∙ mul-zero-left _ _ _
    vanish j (inr r) = cong (mul _ _ (Sq⁺ n (i ∸ j) x)) (b _ r) ∙ mul-zero-right _ _ _
    part : (j : ℕ) → j ≤ i → term j ≡ 0ₖ _
    part j p = cartan-term-below n m i x y j p
      ∙ cong (subst E (cartan-summand-degree n m i j p)) (vanish j (split i j h p))
      ∙ subst-EM-0ₖ (cartan-summand-degree n m i j p)
    total : (k : ℕ) → k ≤ suc i → sumBelowₖ ((n + m) + i) k term ≡ 0ₖ _
    total zero p = refl
    total (suc k) p = cong₂ _+ₖ_ (part k (pred-≤-pred p)) (total k (≤-trans ≤-sucℕ p))
      ∙ rUnitₖ _ (0ₖ _)
