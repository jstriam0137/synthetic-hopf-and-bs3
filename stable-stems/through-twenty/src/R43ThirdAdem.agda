{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43ThirdAdem where

-- Pointwise Adem reductions used in the factorization through Sq³.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import PointwiseAdemNormalForm using (adem)
open import PointwiseAdem using (E; add)

abstract
  sq-3-3-54 : (x : E 54) → Sq⁺ 57 3 (Sq⁺ 54 3 x) ≡ Sq⁺ 55 5 (Sq⁺ 54 1 x)
  sq-3-3-54 = adem 54 3 3 tt

  sq-3-3-55 : (x : E 55) → Sq⁺ 58 3 (Sq⁺ 55 3 x) ≡ Sq⁺ 56 5 (Sq⁺ 55 1 x)
  sq-3-3-55 = adem 55 3 3 tt

  sq-3-2-53 : (x : E 53) → Sq⁺ 55 3 (Sq⁺ 53 2 x) ≡ 0ₖ 58
  sq-3-2-53 = adem 53 3 2 tt

  sq-3-4-51 : (x : E 51) → Sq⁺ 55 3 (Sq⁺ 51 4 x) ≡ Sq⁺ 51 7 x
  sq-3-4-51 = adem 51 3 4 tt

  sq-3-7-51 : (x : E 51) → Sq⁺ 58 3 (Sq⁺ 51 7 x) ≡ Sq⁺ 52 9 (Sq⁺ 51 1 x)
  sq-3-7-51 = adem 51 3 7 tt

  sq-2-7-51 : (x : E 51) → Sq⁺ 58 2 (Sq⁺ 51 7 x) ≡ add 60 (Sq⁺ 52 8 (Sq⁺ 51 1 x)) (Sq⁺ 51 9 x)
  sq-2-7-51 = adem 51 2 7 tt

  sq-1-6-51 : (x : E 51) → Sq⁺ 57 1 (Sq⁺ 51 6 x) ≡ Sq⁺ 51 7 x
  sq-1-6-51 = adem 51 1 6 tt

  sq-1-8-51 : (x : E 51) → Sq⁺ 59 1 (Sq⁺ 51 8 x) ≡ Sq⁺ 51 9 x
  sq-1-8-51 = adem 51 1 8 tt

  sq-4-3-52 : (x : E 52) → Sq⁺ 55 4 (Sq⁺ 52 3 x) ≡ Sq⁺ 54 5 (Sq⁺ 52 2 x)
  sq-4-3-52 = adem 52 4 3 tt

  sq-1-2-52 : (x : E 52) → Sq⁺ 54 1 (Sq⁺ 52 2 x) ≡ Sq⁺ 52 3 x
  sq-1-2-52 = adem 52 1 2 tt

  sq-1-2-55 : (x : E 55) → Sq⁺ 57 1 (Sq⁺ 55 2 x) ≡ Sq⁺ 55 3 x
  sq-1-2-55 = adem 55 1 2 tt

  sq-1-2-58 : (x : E 58) → Sq⁺ 60 1 (Sq⁺ 58 2 x) ≡ Sq⁺ 58 3 x
  sq-1-2-58 = adem 58 1 2 tt

  sq-1-2-57 : (x : E 57) → Sq⁺ 59 1 (Sq⁺ 57 2 x) ≡ Sq⁺ 57 3 x
  sq-1-2-57 = adem 57 1 2 tt

  sq-2-3-52 : (x : E 52) → Sq⁺ 55 2 (Sq⁺ 52 3 x) ≡ add 57 (Sq⁺ 53 4 (Sq⁺ 52 1 x)) (Sq⁺ 52 5 x)
  sq-2-3-52 = adem 52 2 3 tt

  sq-2-3-55 : (x : E 55) → Sq⁺ 58 2 (Sq⁺ 55 3 x) ≡ add 60 (Sq⁺ 56 4 (Sq⁺ 55 1 x)) (Sq⁺ 55 5 x)
  sq-2-3-55 = adem 55 2 3 tt

  sq-1-4-52 : (x : E 52) → Sq⁺ 56 1 (Sq⁺ 52 4 x) ≡ Sq⁺ 52 5 x
  sq-1-4-52 = adem 52 1 4 tt

  sq-1-4-54 : (x : E 54) → Sq⁺ 58 1 (Sq⁺ 54 4 x) ≡ Sq⁺ 54 5 x
  sq-1-4-54 = adem 54 1 4 tt

  sq-1-4-55 : (x : E 55) → Sq⁺ 59 1 (Sq⁺ 55 4 x) ≡ Sq⁺ 55 5 x
  sq-1-4-55 = adem 55 1 4 tt

  sq-7-4-47 : (x : E 47) → Sq⁺ 51 7 (Sq⁺ 47 4 x) ≡ 0ₖ 58
  sq-7-4-47 = adem 47 7 4 tt

  sq-1-4-47 : (x : E 47) → Sq⁺ 51 1 (Sq⁺ 47 4 x) ≡ Sq⁺ 47 5 x
  sq-1-4-47 = adem 47 1 4 tt

  sq-2-5-47 : (x : E 47) → Sq⁺ 52 2 (Sq⁺ 47 5 x) ≡ Sq⁺ 48 6 (Sq⁺ 47 1 x)
  sq-2-5-47 = adem 47 2 5 tt
