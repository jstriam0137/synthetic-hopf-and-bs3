{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReducedOddPeriod where

-- Once there are no elements of order four in a bounded group,
-- there is one odd exponent for all doubles. The argument works
-- with any even multiplier satisfying the same reduction law.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; ·-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Sum.Base as Sum
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PrimeTransfer using (Reduced)
open import ThreeByThree using (Period)
import SmallPrimeTest
private module Parity = SmallPrimeTest.Arithmetic
import OddScalar

module On (G : Group₀) (k : ℕ) (small : Reduced (k · 2) G) where
  private
    module A = GroupStr (snd G)
    t : ℕ → fst G → fst G
    t n x = pos n ℤ[ G ]· x
    m = k · 2
    P : ℕ → Type
    P n = (x : fst G) → Period (suc n) G (t m x)

    commute : (a b : ℕ) (x : fst G) → t a (t b x) ≡ t b (t a x)
    commute a b x = sym (multiply G x a b) ∙ cong (λ j → t j x) (·-comm a b) ∙ multiply G x b a

    half : (r n : ℕ) → P r → suc r ≡ suc n · 2 → P n
    half r n p e x = commute (suc n) m x ∙ small (t (suc n) x) (cong (t m) (sym (commute (suc n) m x))
      ∙ multiply G (t (suc n) (t m x)) k 2
      ∙ cong (t k) (sym (multiply G (t m x) 2 (suc n))
        ∙ cong (λ j → t j (t m x)) (·-comm 2 (suc n) ∙ sym e) ∙ p x)
      ∙ rUnitℤ· G (pos k))

    find : (a n : ℕ) → suc n ≤ a → P n → Σ[ r ∈ ℕ ] P (2 · r)
    find zero n le _ = Empty.rec (¬-<-zero le)
    find (suc a) n le p with Parity.result 2 n (Parity.two n)
    ... | Sum.inl (i , q , e) = find a i (≤-trans q (pred-≤-pred le)) (half n i p e)
    ... | Sum.inr u = OddScalar.length (pos (fst u)) , λ x →
      OddScalar.scalar-period G (t m x) (pos (fst u))
        (commute 2 (fst u) (t m x) ∙ snd u G (t m x) (p x))

  Finite = Σ[ n ∈ ℕ ] ((x : fst G) → Period (suc n) G x)

  abstract
    odd : T.∥ Finite ∥₁ → T.∥ Σ[ r ∈ ℕ ] P (2 · r) ∥₁
    odd = T.map (λ { (n , p) → find (suc n) n ≤-refl
      (λ x → commute (suc n) m x ∙ cong (t m) (p x) ∙ rUnitℤ· G (pos m)) })
