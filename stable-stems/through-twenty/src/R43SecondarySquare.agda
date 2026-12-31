{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43SecondarySquare where

-- Loop the cancellation on Sq² Sq¹ and Sq⁴ + Sq² at the same
-- point as the integral null. This gives a pointwise formula on
-- the comparison fibre, not only a relation on cohomology.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
open import PointwiseAdem using (E; add)
open import SqFreeLoops using (module L) renaming (module At to Sq)
import PointwiseReduction
import PointwiseRotation as R
import EMSecondarySquare
import SphereReductionDomain

module I = SphereReductionDomain.At 54
Y = E 51 × E 53
Z = typ I.Z
P = E 54 × E 55

a : Y → P
a (x , y) = R.first x , R.second x y
b : Z → P
b z = 0ₖ 54 , fst I.s z
H : P → E 61
H (x , y) = R.operation x y

row : E 53 → E 54 → E 60
row x y = add 60 (Sq⁺ 56 4 (Sq⁺ 54 2 (Sq⁺ 53 1 x)))
  (add 60 (Sq⁺ 55 5 (Sq⁺ 54 1 y)) (Sq⁺ 53 7 x))

abstract
    linear : {z : P} (p : z ≡ z) →
      L.val 60 (cong H p) ≡ row (L.val 53 (cong fst p)) (L.val 54 (cong snd p))
    linear p =
      let x = cong fst p
          y = cong snd p
          x₁ = cong (Sq⁺ 54 1) x
          y₁ = cong (Sq⁺ 55 1) y
          x₂ = cong (Sq⁺ 55 2) x₁
          u = cong (Sq⁺ 57 4) x₂
          v = cong (Sq⁺ 56 5) y₁
          w = cong (Sq⁺ 54 7) x
      in L.plus 60 u (cong₂ (_+ₖ_ {G = ℤ/2} {n = 61}) v w) ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = 60})
        (Sq.loop 56 4 x₂ ∙ cong (Sq⁺ 56 4)
          (Sq.loop 54 2 x₁ ∙ cong (Sq⁺ 54 2) (Sq.loop 53 1 x)))
        (L.plus 60 v w ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = 60})
          (Sq.loop 55 5 y₁ ∙ cong (Sq⁺ 55 5) (Sq.loop 54 1 y)) (Sq.loop 53 7 x))

    right : (z : Z) → H (b z) ≡ 0ₖ 61
    right z = cong₂ (add 61)
      (cong (Sq⁺ 57 4) (cong (Sq⁺ 55 2) (Sq⁺-zero 54 1) ∙ Sq⁺-zero 55 2) ∙ Sq⁺-zero 57 4)
      (cong₂ (add 61)
        (cong (Sq⁺ 56 5) (λ i → fst (PointwiseReduction.At.reduction 54 i) z)
          ∙ Sq⁺-zero 56 5) (Sq⁺-zero 54 7)
        ∙ rUnitₖ 61 (0ₖ 61))
      ∙ rUnitₖ 61 (0ₖ 61)

    origin : a (0ₖ 51 , 0ₖ 53) ≡ b (pt I.Z)
    origin = cong₂ _,_ (cong (Sq⁺ 52 2) (Sq⁺-zero 51 1) ∙ Sq⁺-zero 52 2)
      (cong₂ (add 55) (Sq⁺-zero 51 4) (Sq⁺-zero 53 2) ∙ rUnitₖ 55 _ ∙ sym (snd I.s))

module S = EMSecondarySquare.At ℤ/2 59 a b H (0ₖ 61)
  (λ y → R.cancel (fst y) (snd y)) right
module B = S.From (0ₖ 51 , 0ₖ 53) (pt I.Z) origin

module At (y : Y) (z : Z) (h : a y ≡ b z) where
  obstruction : E 60
  obstruction = B.residual {y} {z} h
  module Null (p : y ≡ (0ₖ 51 , 0ₖ 53)) (q : z ≡ pt I.Z) where
    private module U = B.Over y z p q using (free-loop; loop)
    first : E 53
    first = L.val 53 (cong fst (U.loop h))
    second : E 54
    second = L.val 54 (cong snd (U.loop h))
    abstract
      formula : row first second ≡ obstruction
      formula = sym (linear (U.loop h)) ∙ U.free-loop h
