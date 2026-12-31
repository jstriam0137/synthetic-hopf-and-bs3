{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DyadicScale where

-- Iterated doubling agrees with integer multiplication by 2^r.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.TwoPrimaryReadout using (multiply)
open import DyadicPowers using (dyadic)

module _ (G : Group₀) where
  private module A = GroupStr (snd G)
  abstract
    doubles : (r : ℕ) (x : fst G) → dyadic G r x ≡ pos (2 ^ r) ℤ[ G ]· x
    doubles zero x = sym (A.·IdR x)
    doubles (suc r) x = cong (λ z → z A.· z) (doubles r x)
      ∙ cong (pos (2 ^ r) ℤ[ G ]· x A.·_) (sym (A.·IdR _)) ∙ sym (multiply G x 2 (2 ^ r))
