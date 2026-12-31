{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyPrimeRange where

-- Among odd primes in the twentieth stem it suffices to test
-- 3, 5 and 7. The gap after the first occurrence eliminates 11.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; _·_)
open import Cubical.Data.Nat.Order using (≤SumLeft; _<_)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Algebra.Group.Base using (Group₀)
open import PrimaryVanishing using (Free)
open import FirstPrimeCharts using (Prime; certify)
import NineteenOddSupport
import FirstPrimeCharts
import FirstPrimeGap

Range : (i : ℕ) → 19 < 2 + (9 + i) · 2
Range i = ≤SumLeft {n = 20} {k = i · 2}

module High (i : ℕ) (h : Prime (12 + i)) = FirstPrimeCharts.At.Below (9 + i) h 19 (Range i)
module Gap = FirstPrimeGap.At 8 (certify 8 refl)
module Only (G : Group₀) (five : Free 5 G) (seven : Free 7 G) (eleven : Free 11 G)
  (above : (i : ℕ) → Prime (12 + i) → Free (12 + i) G) where
  private module A = NineteenOddSupport.At G five seven above
  abstract
    outside : (i : ℕ) → Prime (3 + i) → ((3 + i) ≡ 3) ⊎ Free (3 + i) G
    outside i p = Sum.map (λ x → x) (Sum.rec (λ t → subst (λ q → Free q G) (sym t) eleven)
      (λ x → x)) (A.outside i p)
