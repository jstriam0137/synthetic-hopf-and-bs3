{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientCauchy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Cohomology.EilenbergMacLane.Base using (subst-EM-0ₖ)
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.CoefficientMonomial
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.CoefficientAlgebra using (transport-addition; sum-helper-additive)
import HopfInvariantOne.SteenrodSource.FiniteCoefficientSum as FinSum

Series : Type
Series = (k : ℕ) → EM ℤ/2 k

-- The displayed finite Cauchy sum, with the exact degree witness carried
-- by each summand. It has k+1 terms indexed by the second coefficient.
convolution : Series → Series → Series
convolution = sum {A = EM ℤ/2} (λ {n} → _+ₖ_ {G = ℤ/2} {n = n}) mul

abstract
  convolution-add-left : (f g h : Series) (k : ℕ)
    → convolution (λ j → f j +ₖ g j) h k ≡ convolution f h k +ₖ convolution g h k
  convolution-add-left f g h k =
    cong (λ u → sum-helper≤ k u (_+ₖ_ {G = ℤ/2} {n = k}) k (0 , refl))
      (funExt λ j → funExt λ p →
        cong (subst (EM ℤ/2) (snd p)) (mul-distrib-right (fst p) j (f (fst p)) (g (fst p)) (h j))
        ∙ transport-addition (snd p) _ _)
    ∙ sum-helper-additive k k _ _ k (0 , refl)

  convolution-monomial : (c n : ℕ) (b : EM ℤ/2 c) (v : EM ℤ/2 ˣ n) (k : ℕ)
    → convolution (coefficient c (constant-vector c b)) (coefficient n v) k
      ≡ coefficient (c + n) (scale-left c n b v) k
  convolution-monomial c n b v k with Dichotomyℕ c k
  ... | inl (d , q) =
    FinSum.FixedDegree.sum-single k k term d (c , total) off
    ∙ cong (subst (EM ℤ/2) total)
        (cong (λ z → mul c d z (coefficient n v d)) (coefficient-constant-top c b))
    ∙ sym (coefficient-index (c + n) (scale-left c n b v) total
      ∙ cong (subst (EM ℤ/2) total) (coefficient-scale-left c n b v d))
    where
    total : c + d ≡ k
    total = +-comm c d ∙ q
    term : (j : ℕ) → j ≤ k → EM ℤ/2 k
    term j p = subst (EM ℤ/2) (snd p)
      (mul (fst p) j (coefficient c (constant-vector c b) (fst p)) (coefficient n v j))
    off : (j : ℕ) (p : j ≤ k) → ¬ (j ≡ d) → term j p ≡ 0ₖ k
    off j p neq =
      cong (subst (EM ℤ/2) (snd p))
        (cong (λ z → mul (fst p) j z (coefficient n v j))
          (coefficient-constant-off c b (fst p)
            (λ equal → neq (inj-m+ (cong (_+ j) (sym equal) ∙ snd p ∙ sym total))))
          ∙ mul-zero-left (fst p) j (coefficient n v j))
      ∙ subst-EM-0ₖ (snd p)
  ... | inr less =
    FinSum.FixedDegree.sum-zero-helper k k term k (0 , refl)
      (λ j _ p →
        cong (subst (EM ℤ/2) (snd p))
          (cong (λ z → mul (fst p) j z (coefficient n v j))
            (coefficient-constant-below c b (fst p)
              (≤-trans (suc-≤-suc (j , +-comm j (fst p) ∙ snd p)) less))
            ∙ mul-zero-left (fst p) j (coefficient n v j))
        ∙ subst-EM-0ₖ (snd p))
    ∙ sym (coefficient-scale-left-below c n b v k less)
    where
    term : (j : ℕ) → j ≤ k → EM ℤ/2 k
    term j p = subst (EM ℤ/2) (snd p)
      (mul (fst p) j (coefficient c (constant-vector c b) (fst p)) (coefficient n v j))

add-vector-zero : (n : ℕ) (v : EM ℤ/2 ˣ n) → add-vector n v (zero-vector n) ≡ v
add-vector-zero zero a = rUnitₖ {G = ℤ/2} 0 a
add-vector-zero (suc n) (v , a) = ΣPathP (add-vector-zero n v , rUnitₖ (suc n) a)

abstract
  coefficient-split : (n : ℕ) (v : EM ℤ/2 ˣ n) (a : EM ℤ/2 (suc n)) (k : ℕ)
    → coefficient (suc n) (v , a) k
      ≡ coefficient n v k +ₖ coefficient (suc n) (constant-vector (suc n) a) k
  coefficient-split n v a k =
    cong (λ z → coefficient (suc n) z k)
      (sym (ΣPathP (add-vector-zero n v , lUnitₖ (suc n) a)))
    ∙ coefficient-add (suc n) (raise-total n v) (constant-vector (suc n) a) k
    ∙ cong (λ z → _+ₖ_ {G = ℤ/2} {n = k} z (coefficient (suc n) (constant-vector (suc n) a) k))
        (coefficient-raise n v k)

  -- The independent Horner product agrees at every coefficient with the
  -- conventional finite Cauchy convolution, including all zero tails.
  product-vector-Cauchy : (n m : ℕ) (v : EM ℤ/2 ˣ n) (w : EM ℤ/2 ˣ m) (k : ℕ)
    → coefficient (n + m) (product-vector n m v w) k
      ≡ convolution (coefficient n v) (coefficient m w) k
  product-vector-Cauchy zero m a w k = sym (convolution-monomial 0 m a w k)
  product-vector-Cauchy (suc n) m (v , a) w k =
    coefficient-add (suc (n + m)) (raise-total (n + m) (product-vector n m v w))
      (scale-left (suc n) m a w) k
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = k})
        (coefficient-raise (n + m) (product-vector n m v w) k ∙ product-vector-Cauchy n m v w k)
        (sym (convolution-monomial (suc n) m a w k))
    ∙ sym (convolution-add-left (coefficient n v) (coefficient (suc n) (constant-vector (suc n) a))
        (coefficient m w) k)
    ∙ cong (λ f → convolution f (coefficient m w) k)
        (sym (funExt (coefficient-split n v a)))
