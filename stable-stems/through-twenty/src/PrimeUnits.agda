{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PrimeUnits where

-- The arithmetic hypothesis used in the James word comparisons
-- follows from primality in the ordinary sense. If p = r + mk,
-- then multiplication by (p−1)k followed by m acts as r on
-- every group element killed by p. Recurse on the remainder.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; ·-comm; +-comm; snotz)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤SumLeft; suc-≤-suc; <-trans; <-wellfounded)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; mod<; ≡remainder+quotient)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Int.Properties using (pos+)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Induction.WellFounded using (module WFI)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)

Prime : ℕ → Type₀
Prime p = (2 ≤ p) × ((m k : ℕ) → 2 ≤ m → m < p → ¬ (m · k ≡ p))

private
  module Euclid (n : ℕ) (prime : Prime (suc n)) where
    p = suc n
    module Ind = WFI <-wellfounded

    abstract
      remainder : (m k r : ℕ) → r + m · k ≡ p →
        (A : Group₀) (x : fst A) → pos p ℤ[ A ]· x ≡ GroupStr.1g (snd A) →
        pos n ℤ[ A ]· (pos k ℤ[ A ]· (pos m ℤ[ A ]· x)) ≡ pos r ℤ[ A ]· x
      remainder m k r e A x t = cong (pos n ℤ[ A ]·_) (sym (multiply A x k m))
        ∙ GroupTheory.·CancelL A (pos (k · m) ℤ[ A ]· x)
          (sym (multiply A x p (k · m)) ∙ cong (λ j → pos j ℤ[ A ]· x) (·-comm p (k · m))
           ∙ multiply A x (k · m) p ∙ cong (pos (k · m) ℤ[ A ]·_) t ∙ rUnitℤ· A (pos (k · m))
           ∙ sym (sym (distrℤ· A x (pos (k · m)) (pos r))
             ∙ cong (_ℤ[ A ]· x) (sym (pos+ (k · m) r))
             ∙ cong (λ j → pos j ℤ[ A ]· x)
                (+-comm (k · m) r ∙ cong (r +_) (·-comm k m) ∙ e) ∙ t))

      extend : (m k r : ℕ) → r + m · k ≡ p → Inverse p r → Inverse p m
      extend m k r e (i , v) = i · (n · k) , λ A x t →
        multiply A (pos m ℤ[ A ]· x) i (n · k) ∙ cong (pos i ℤ[ A ]·_)
          (multiply A (pos m ℤ[ A ]· x) n k ∙ remainder m k r e A x t) ∙ v A x t

    Goal : ℕ → Type₁
    Goal m = m < p → ¬ (m ≡ zero) → Inverse p m

    step : (m : ℕ) → ((r : ℕ) → r < m → Goal r) → Goal m
    step zero rec h z = Empty.rec (z refl)
    step 1 rec h z = inverse p 1 1 0 refl
    step m@(suc (suc i)) rec h z =
      extend m k r e (rec r b (<-trans b h)
        (λ t → snd prime m k ≤SumLeft h (cong (_+ m · k) (sym t) ∙ e)))
      where
      r = p mod m
      k = quotient p / m
      b = mod< (suc i) p
      e = ≡remainder+quotient m p

    all : (m : ℕ) → Goal m
    all = Ind.induction {P = Goal} step

abstract
  units : (q : ℕ) → Prime (3 + q) → (k : ℕ) → k < suc q → Inverse (3 + q) (2 + k)
  units q prime k h = Euclid.all (2 + q) prime (2 + k)
    (suc-≤-suc (suc-≤-suc h)) snotz
