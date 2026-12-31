{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43Comparison where

-- The low comparison square commutes by specified Adem paths.
-- It takes only the two first-square nulls as arguments.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ; lUnitₖ; assocₖ; commₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive; Sq⁺-zero)
open import PointwiseAdemNormalForm using (adem)

open import PointwiseAdem

import PointwiseRotation as R

private
  abstract
    one-four : (x : E 47) → Sq⁺ 51 1 (Sq⁺ 47 4 x) ≡ Sq⁺ 47 5 x
    one-four = adem 47 1 4 tt

    two-five : (x : E 47) → Sq⁺ 52 2 (Sq⁺ 47 5 x) ≡ Sq⁺ 48 6 (Sq⁺ 47 1 x)
    two-five = adem 47 2 5 tt

    four-four : (x : E 47) → Sq⁺ 51 4 (Sq⁺ 47 4 x) ≡
      add 55 (Sq⁺ 49 6 (Sq⁺ 47 2 x)) (Sq⁺ 48 7 (Sq⁺ 47 1 x))
    four-four = adem 47 4 4 tt

    two-four : (x : E 49) → Sq⁺ 53 2 (Sq⁺ 49 4 x) ≡
      add 55 (Sq⁺ 50 5 (Sq⁺ 49 1 x)) (Sq⁺ 49 6 x)
    two-four = adem 49 2 4 tt

    one-two : (x : E 47) → Sq⁺ 49 1 (Sq⁺ 47 2 x) ≡ Sq⁺ 47 3 x
    one-two = adem 47 1 2 tt

    five-three : (x : E 47) → Sq⁺ 50 5 (Sq⁺ 47 3 x) ≡ 0ₖ 55
    five-three = adem 47 5 3 tt

    exchange : (p q r : E 55) → add 55 (add 55 p r) (add 55 q r) ≡ add 55 q p
    exchange p q r = cong (add 55 (add 55 p r)) (commₖ 55 q r)
      ∙ assocₖ 55 (add 55 p r) r q
      ∙ cong (λ z → add 55 z q)
          (sym (assocₖ 55 p r r) ∙ cong (add 55 p) (+ₖ≡id-ℤ/2 55 r) ∙ rUnitₖ 55 p)
      ∙ commₖ 55 p q

third : E 51 → E 47 → E 51
third x u = add 51 x (Sq⁺ 47 4 u)
fifth : E 51 → E 47 → E 53
fifth v u = add 53 (Sq⁺ 51 2 v) (Sq⁺ 49 4 (Sq⁺ 47 2 u))

abstract
  first : (x : E 51) (u : E 47) → Sq⁺ 51 1 x ≡ 0ₖ 52 → Sq⁺ 47 1 u ≡ 0ₖ 48 →
    R.first (third x u) ≡ 0ₖ 54
  first x u a b = cong (Sq⁺ 52 2) (Sq⁺-additive 51 1 x (Sq⁺ 47 4 u)
      ∙ cong₂ (add 52) a (one-four u) ∙ lUnitₖ 52 _)
    ∙ two-five u ∙ cong (Sq⁺ 48 6) b ∙ Sq⁺-zero 48 6

  second : (x v : E 51) (u : E 47) → Sq⁺ 47 1 u ≡ 0ₖ 48 →
    R.second (third x u) (fifth v u) ≡ add 55 (Sq⁺ 53 2 (Sq⁺ 51 2 v)) (Sq⁺ 51 4 x)
  second x v u e = cong₂ (add 55)
    (Sq⁺-additive 51 4 x (Sq⁺ 47 4 u)
      ∙ cong (add 55 (Sq⁺ 51 4 x))
        (four-four u ∙ cong (add 55 (Sq⁺ 49 6 (Sq⁺ 47 2 u)))
          (cong (Sq⁺ 48 7) e ∙ Sq⁺-zero 48 7) ∙ rUnitₖ 55 _))
    (Sq⁺-additive 53 2 (Sq⁺ 51 2 v) (Sq⁺ 49 4 (Sq⁺ 47 2 u))
      ∙ cong (add 55 (Sq⁺ 53 2 (Sq⁺ 51 2 v)))
        (two-four (Sq⁺ 47 2 u)
         ∙ cong (λ z → add 55 z (Sq⁺ 49 6 (Sq⁺ 47 2 u))) (cong (Sq⁺ 50 5) (one-two u) ∙ five-three u)
         ∙ lUnitₖ 55 _))
    ∙ exchange _ _ _

  primary : (v : E 51) → Sq⁺ 53 2 (Sq⁺ 51 2 v) ≡ Sq⁺ 54 1 (Sq⁺ 52 2 (Sq⁺ 51 1 v))
  primary v = adem 51 2 2 tt v ∙ sym (adem 52 1 2 tt (Sq⁺ 51 1 v))
