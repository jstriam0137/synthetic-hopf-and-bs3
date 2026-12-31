{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43JoinedArms where

-- The common value of the two arms is Sq¹ Sq⁸ of an integral reduction.
-- The arms separate on restrictions where the Bockstein of x contracts.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ; rUnitₖ; assocₖ; commₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive; Sq⁺-zero)
open import PointwiseAdemNormalForm using (adem)
open import PointwiseAdem using (E; add)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
import EMTrackClass
module Δ (k : ℕ) = EMTrackClass.At ℤ/2 k
import FirstSquareCore as Core
open import R43IntegralTriangles using (module D51; module D52; module D55; module D59; module D60; P; Q)
import R43ThirdIntegral as Third

open import R43ThirdAdem
import PointwiseRotation as Old
import R43SecondarySquare as S
import R43AlignedDrop as Drop

F : E 54 → E 61
F u = add 61 (Sq⁺ 57 4 (Sq⁺ 55 2 (Sq⁺ 54 1 u))) (Sq⁺ 54 7 u)

V : E 55 → E 61
V v = Q (Sq⁺ 55 3 v)

T : typ D52.Z → E 54
T t = Sq⁺ 52 2 (D52.red t)
w : typ D52.Z → E 60
w t = Sq⁺ 52 8 (D52.red t)
common : typ D52.Z → E 61
common t = D60.first (w t)
t = D51.beta

private
  abstract
    sq-4-5-52 : (x : E 52) → Sq⁺ 57 4 (Sq⁺ 52 5 x) ≡ add 61 (Sq⁺ 54 7 (Sq⁺ 52 2 x)) (add 61 (Sq⁺ 53 8 (Sq⁺ 52 1 x)) (Sq⁺ 52 9 x))
    sq-4-5-52 = adem 52 4 5 tt

    sq-1-8-52 : (x : E 52) → Sq⁺ 60 1 (Sq⁺ 52 8 x) ≡ Sq⁺ 52 9 x
    sq-1-8-52 = adem 52 1 8 tt

    cancel : (x y : E 61) → add 61 (add 61 x y) x ≡ y
    cancel x y = cong (λ z → add 61 z x) (commₖ 61 x y)
      ∙ sym (assocₖ 61 y x x) ∙ cong (add 61 y) (+ₖ≡id-ℤ/2 61 x) ∙ rUnitₖ 61 y

    first : (s : typ D52.Z) → Sq⁺ 52 1 (D52.red s) ≡ 0ₖ 53
    first s = sym (D52.reads refl (Sq⁺∙ 52 1) refl (D52.red s)) ∙ D52.integral s

abstract
  left : (s : typ D52.Z) → F (T s) ≡ common s
  left s = cong (λ z → add 61 (Sq⁺ 57 4 z) (Sq⁺ 54 7 (T s)))
    (cong (Sq⁺ 55 2) (sq-1-2-52 x) ∙ sq-2-3-52 x
      ∙ cong (λ z → add 57 z (Sq⁺ 52 5 x)) (cong (Sq⁺ 53 4) (first s) ∙ Sq⁺-zero 53 4)
      ∙ lUnitₖ 57 _)
    ∙ cong (λ z → add 61 z (Sq⁺ 54 7 (T s)))
      (sq-4-5-52 x ∙ cong (add 61 (Sq⁺ 54 7 (T s)))
        (cong (λ z → add 61 z (Sq⁺ 52 9 x)) (cong (Sq⁺ 53 8) (first s) ∙ Sq⁺-zero 53 8)
          ∙ lUnitₖ 61 _))
    ∙ cancel (Sq⁺ 54 7 (T s)) (Sq⁺ 52 9 x)
    ∙ sym (D60.reads refl (Sq⁺∙ 60 1) refl (w s) ∙ sq-1-8-52 x)
    where
    x : E 52
    x = D52.red s

  convert : (x : E 51) → Old.first x ≡ T (t x)
  convert x = cong (Sq⁺ 52 2) (sym (D51.reads refl (Sq⁺∙ 51 1) refl x))

at-left : (x : E 51) → F (Old.first x) ≡ common (t x)
at-left x = cong F (convert x) ∙ left (t x)

abstract
  at-zero : F (0ₖ 54) ≡ 0ₖ 61
  at-zero = cong₂ (add 61)
    (cong (Sq⁺ 57 4) (cong (Sq⁺ 55 2) (Sq⁺-zero 54 1) ∙ Sq⁺-zero 55 2) ∙ Sq⁺-zero 57 4)
    (Sq⁺-zero 54 7) ∙ rUnitₖ 61 _

  seven : (x : E 51) (y : E 53) → Sq⁺ 55 3 (Old.second x y) ≡ Sq⁺ 51 7 x
  seven x y = Sq⁺-additive 55 3 _ _ ∙ cong₂ (add 58) (sq-3-4-51 x) (sq-3-2-53 y)
    ∙ rUnitₖ 58 _

  bridge : (x : E 51) → Sq⁺ 58 2 (Sq⁺ 51 7 x) ≡
    add 60 (w (t x)) (D59.first (Sq⁺ 51 8 x))
  bridge x = sq-2-7-51 x ∙ cong₂ (add 60)
    (cong (Sq⁺ 52 8) (sym (D51.reads refl (Sq⁺∙ 51 1) refl x)))
    (sym (D59.reads refl (Sq⁺∙ 59 1) refl (Sq⁺ 51 8 x) ∙ sq-1-8-51 x))

other : (x : E 51) → Q (Sq⁺ 51 7 x) ≡ common (t x)
other x = cong D60.first (bridge x) ∙ Drop.drop (w (t x)) (Sq⁺ 51 8 x)

at-right : (x : E 51) (y : E 53) → V (Old.second x y) ≡ common (t x)
at-right x y = cong Q (seven x y) ∙ other x

abstract

  to-P : (z : S.Z) → Sq⁺ 55 3 (fst S.I.s z) ≡ P z
  to-P z = cong (Sq⁺ 55 3) (λ i → Core.red-path 53 (~ i) z)
    ∙ sym (R43IntegralTriangles.third55 (D55.red z))

at-bottom : (z : S.Z) → V (fst S.I.s z) ≡ 0ₖ 61
at-bottom z = cong Q (to-P z) ∙ Third.erase z
