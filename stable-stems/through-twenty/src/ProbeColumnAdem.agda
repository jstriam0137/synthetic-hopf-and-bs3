{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeColumnAdem where

-- Pointwise Adem relations for the three comparison columns.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import PointwiseAdemNormalForm using (adem)
open import PointwiseAdem using (add; E)

abstract
  first-two : (x : E 51) → Sq⁺ 53 1 (Sq⁺ 51 2 x) ≡ Sq⁺ 51 3 x
  first-two = adem 51 1 2 tt

  two-three : (x : E 51) → Sq⁺ 54 2 (Sq⁺ 51 3 x) ≡ add 56 (Sq⁺ 52 4 (Sq⁺ 51 1 x)) (Sq⁺ 51 5 x)
  two-three = adem 51 2 3 tt

  four-five : (x : E 51) → Sq⁺ 56 4 (Sq⁺ 51 5 x) ≡ add 60 (Sq⁺ 53 7 (Sq⁺ 51 2 x)) (add 60 (Sq⁺ 52 8 (Sq⁺ 51 1 x)) (Sq⁺ 51 9 x))
  four-five = adem 51 4 5 tt

  four-four : (x : E 52) → Sq⁺ 56 4 (Sq⁺ 52 4 x) ≡ add 60 (Sq⁺ 54 6 (Sq⁺ 52 2 x)) (Sq⁺ 53 7 (Sq⁺ 52 1 x))
  four-four = adem 52 4 4 tt

  first-four : (x : E 49) → Sq⁺ 53 1 (Sq⁺ 49 4 x) ≡ Sq⁺ 49 5 x
  first-four = adem 49 1 4 tt

  two-five : (x : E 49) → Sq⁺ 54 2 (Sq⁺ 49 5 x) ≡ Sq⁺ 50 6 (Sq⁺ 49 1 x)
  two-five = adem 49 2 5 tt

  chi-two : (x : E 47) → Sq⁺ 49 1 (Sq⁺ 47 2 x) ≡ Sq⁺ 47 3 x
  chi-two = adem 47 1 2 tt

  four-six : (x : E 50) → Sq⁺ 56 4 (Sq⁺ 50 6 x) ≡ add 60 (Sq⁺ 52 8 (Sq⁺ 50 2 x)) (Sq⁺ 50 10 x)
  four-six = adem 50 4 6 tt

  chi-three : (x : E 47) → Sq⁺ 50 2 (Sq⁺ 47 3 x) ≡ add 52 (Sq⁺ 48 4 (Sq⁺ 47 1 x)) (Sq⁺ 47 5 x)
  chi-three = adem 47 2 3 tt

  chi-four : (x : E 47) → Sq⁺ 51 1 (Sq⁺ 47 4 x) ≡ Sq⁺ 47 5 x
  chi-four = adem 47 1 4 tt

  seven-four : (x : E 49) → Sq⁺ 53 7 (Sq⁺ 49 4 x) ≡ 0ₖ 60
  seven-four = adem 49 7 4 tt

  three-four : (x : E 47) → Sq⁺ 51 3 (Sq⁺ 47 4 x) ≡ Sq⁺ 47 7 x
  three-four = adem 47 3 4 tt

  six-seven : (x : E 47) → Sq⁺ 54 6 (Sq⁺ 47 7 x) ≡ add 60 (Sq⁺ 50 10 (Sq⁺ 47 3 x)) (add 60 (Sq⁺ 48 12 (Sq⁺ 47 1 x)) (Sq⁺ 47 13 x))
  six-seven = adem 47 6 7 tt

  first-twelve : (x : E 47) → Sq⁺ 59 1 (Sq⁺ 47 12 x) ≡ Sq⁺ 47 13 x
  first-twelve = adem 47 1 12 tt
