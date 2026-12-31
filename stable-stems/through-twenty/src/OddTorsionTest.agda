{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddTorsionTest where

-- Tests for all odd-order elements at once, from the primes
-- three and five and one comparison away from two, three and five.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import StemSeven.TorsionTransfer using (two)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PrimeTransfer using (Reduced)
open import PrimaryVanishing using (Free)
import SmallPrimeTest

module At (G : Group₀) where
  module P = SmallPrimeTest.Test G
  open P using (times; Period; Clear; Away; unit)

  private
    abstract
      commute : (m n : ℕ) (x : fst G) → times m (times n x) ≡ times n (times m x)
      commute m n x = sym (multiply G x m n)
        ∙ cong (λ j → times j x) (·-comm m n) ∙ multiply G x n m

      scale : (m n : ℕ) (x : fst G) → Period m x → Period m (times n x)
      scale m n x a = commute m n x ∙ cong (times n) a ∙ rUnitℤ· G (pos n)

      clear : (r : ℕ) (x : fst G) → Period (suc (2 · r)) x → Clear 2 x
      clear r x a n t = sym (snd (two r) G _ (scale (suc (2 · r)) n x a))
        ∙ cong (times (fst (two r))) t ∙ rUnitℤ· G (pos (fst (two r)))

  abstract
    vanish : Away → Free 3 G → Free 5 G → (r : ℕ) → Free (suc (2 · r)) G
    vanish away a b r x t = P.At.vanish away x (clear r x t)
      (λ _ → a _) (λ _ → b _) (2 · r) t

    three : Away → Reduced 3 G → Free 5 G → (r : ℕ) → (x : fst G)
      → Period (suc (2 · r)) x → Period 3 x
    three away a b r x t = P.At.vanish away (times 3 x) (clear r _ q)
      (λ n p → sym (commute 3 n x) ∙ a _ (cong (times 3) (commute 3 n x) ∙ p))
      (λ _ → b _) (2 · r) q
      where
      q : Period (suc (2 · r)) (times 3 x)
      q = scale (suc (2 · r)) 3 x t
