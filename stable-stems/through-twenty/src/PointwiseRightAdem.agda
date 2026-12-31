{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointwiseRightAdem where

-- Actual paths of operations. The degree, word and output are
-- specified before passing to cohomology.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import PointwiseAdemNormalForm using (adem)

open import PointwiseAdem using (E; add)

abstract
  sq-2-3-51 : (x : E 51) → Sq⁺ 54 2 (Sq⁺ 51 3 x) ≡ add 56 (Sq⁺ 52 4 (Sq⁺ 51 1 x)) (Sq⁺ 51 5 x)
  sq-2-3-51 = adem 51 2 3 tt

  sq-1-3-48 : (x : E 48) → Sq⁺ 51 1 (Sq⁺ 48 3 x) ≡ 0ₖ 52
  sq-1-3-48 = adem 48 1 3 tt

  sq-8-5-51 : (x : E 51) → Sq⁺ 56 8 (Sq⁺ 51 5 x) ≡ Sq⁺ 55 9 (Sq⁺ 51 4 x)
  sq-8-5-51 = adem 51 8 5 tt

  sq-4-3-48 : (x : E 48) → Sq⁺ 51 4 (Sq⁺ 48 3 x) ≡ Sq⁺ 50 5 (Sq⁺ 48 2 x)
  sq-4-3-48 = adem 48 4 3 tt

  sq-9-5-50 : (x : E 50) → Sq⁺ 55 9 (Sq⁺ 50 5 x) ≡ 0ₖ 64
  sq-9-5-50 = adem 50 9 5 tt

  sq-3-3-48 : (x : E 48) → Sq⁺ 51 3 (Sq⁺ 48 3 x) ≡ Sq⁺ 49 5 (Sq⁺ 48 1 x)
  sq-3-3-48 = adem 48 3 3 tt

  sq-1-4-50 : (x : E 50) → Sq⁺ 54 1 (Sq⁺ 50 4 x) ≡ Sq⁺ 50 5 x
  sq-1-4-50 = adem 50 1 4 tt

  sq-3-5-50 : (x : E 50) → Sq⁺ 55 3 (Sq⁺ 50 5 x) ≡ Sq⁺ 51 7 (Sq⁺ 50 1 x)
  sq-3-5-50 = adem 50 3 5 tt

  sq-6-7-51 : (x : E 51) → Sq⁺ 58 6 (Sq⁺ 51 7 x) ≡ add 64 (Sq⁺ 54 10 (Sq⁺ 51 3 x)) (add 64 (Sq⁺ 52 12 (Sq⁺ 51 1 x)) (Sq⁺ 51 13 x))
  sq-6-7-51 = adem 51 6 7 tt

  sq-1-2-48 : (x : E 48) → Sq⁺ 50 1 (Sq⁺ 48 2 x) ≡ Sq⁺ 48 3 x
  sq-1-2-48 = adem 48 1 2 tt

  sq-1-1-50 : (x : E 50) → Sq⁺ 51 1 (Sq⁺ 50 1 x) ≡ 0ₖ 52
  sq-1-1-50 = adem 50 1 1 tt

  sq-1-12-51 : (x : E 51) → Sq⁺ 63 1 (Sq⁺ 51 12 x) ≡ Sq⁺ 51 13 x
  sq-1-12-51 = adem 51 1 12 tt

  sq-1-2-52 : (x : E 52) → Sq⁺ 54 1 (Sq⁺ 52 2 x) ≡ Sq⁺ 52 3 x
  sq-1-2-52 = adem 52 1 2 tt
