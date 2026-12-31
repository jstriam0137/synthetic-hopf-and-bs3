{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointwiseAdem where

-- Actual paths of operations. The degree, word and output are
-- specified before passing to cohomology.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import PointwiseAdemNormalForm using (adem)

E : ℕ → Type
E = EM ℤ/2
add : (n : ℕ) → E n → E n → E n
add n = _+ₖ_ {G = ℤ/2} {n = n}

abstract
  first-eight : (x : E 51) → Sq⁺ 59 1 (Sq⁺ 51 8 x) ≡ Sq⁺ 51 9 x
  first-eight = adem 51 1 8 tt

  four-nine : (x : E 51) → Sq⁺ 60 4 (Sq⁺ 51 9 x) ≡ add 64 (Sq⁺ 53 11 (Sq⁺ 51 2 x)) (Sq⁺ 52 12 (Sq⁺ 51 1 x))
  four-nine = adem 51 4 9 tt

  four-six : (x : E 54) → Sq⁺ 60 4 (Sq⁺ 54 6 x) ≡ add 64 (Sq⁺ 56 8 (Sq⁺ 54 2 x)) (Sq⁺ 54 10 x)
  four-six = adem 54 4 6 tt

  four-eight : (x : E 52) → Sq⁺ 60 4 (Sq⁺ 52 8 x) ≡ add 64 (Sq⁺ 54 10 (Sq⁺ 52 2 x)) (add 64 (Sq⁺ 53 11 (Sq⁺ 52 1 x)) (Sq⁺ 52 12 x))
  four-eight = adem 52 4 8 tt

  first-ten : (x : E 53) → Sq⁺ 63 1 (Sq⁺ 53 10 x) ≡ Sq⁺ 53 11 x
  first-ten = adem 53 1 10 tt

  first-first : (x : E 51) → Sq⁺ 52 1 (Sq⁺ 51 1 x) ≡ 0ₖ 53
  first-first = adem 51 1 1 tt

  two-two : (x : E 52) → Sq⁺ 54 2 (Sq⁺ 52 2 x) ≡ Sq⁺ 53 3 (Sq⁺ 52 1 x)
  two-two = adem 52 2 2 tt

  three-three : (x : E 52) → Sq⁺ 55 3 (Sq⁺ 52 3 x) ≡ Sq⁺ 53 5 (Sq⁺ 52 1 x)
  three-three = adem 52 3 3 tt
