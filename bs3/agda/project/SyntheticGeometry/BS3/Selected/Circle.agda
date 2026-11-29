{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.Circle where

-- The literal double suspension used by HopfStage.v, with an oriented
-- coordinate on the ordinary circle.  Only the circle operation is
-- expressed in this coordinate; the subsequent quaternionic operation
-- is the actual nine-clause Cayley--Dickson join construction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Homotopy.Connected
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.S1 as S1
import Cubical.HITs.Sn.Properties as Sn
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.SuspensionInversion as Reflection
import SyntheticGeometry.BS3.CayleyDickson as CD

Real : Type₀
Real = S.Susp ⊥
C : Type₀
C = S.Susp Real
C-point : C
C-point = S.north

private
  real-coordinate : Iso Real Bool
  Iso.fun real-coordinate S.north = false
  Iso.fun real-coordinate S.south = true
  Iso.inv real-coordinate false = S.north
  Iso.inv real-coordinate true = S.south
  Iso.sec real-coordinate false = refl
  Iso.sec real-coordinate true = refl
  Iso.ret real-coordinate S.north = refl
  Iso.ret real-coordinate S.south = refl

circle-iso : Iso C S1.S¹
circle-iso = compIso (S.congSuspIso real-coordinate) (invIso S.S¹IsoSuspBool)
circle-coordinate : (C , C-point) ≃∙ (S1.S¹ , S1.base)
circle-coordinate = isoToEquiv circle-iso , refl
encode : C → S1.S¹
encode = Iso.fun circle-iso
decode : S1.S¹ → C
decode = Iso.inv circle-iso

generator : C-point ≡ C-point
generator = S.merid S.north ∙ sym (S.merid S.south)
generator-calibration : cong encode generator ≡ S1.loop
generator-calibration = cong-∙ encode (S.merid S.north) (sym (S.merid S.south))
  ∙ sym (rUnit S1.loop)
inverse-generator-calibration : cong decode S1.loop ≡ generator
inverse-generator-calibration = cong-∙ (S.suspFun (Iso.inv real-coordinate))
  (S.merid false) (sym (S.merid true))

C-groupoid : isGroupoid C
C-groupoid = isOfHLevelRetractFromIso 3 circle-iso S1.isGroupoidS¹
C-connected : isConnected 2 C
C-connected = isConnectedRetractFromIso 2 circle-iso (Sn.sphereConnected 1)

real-negative : Real → Real
real-negative = S.invSusp
conjugate : C → C
conjugate = S.suspFun real-negative
negative : C → C
negative x = S.invSusp (conjugate x)
negative-identity : (x : C) → negative x ≡ x
negative-identity = Reflection.Stable.negative-identity ⊥

conjugate-coordinate : (x : C) → encode (conjugate x) ≡ S1.invLooper (encode x)
conjugate-coordinate S.north = refl
conjugate-coordinate S.south = sym S1.loop
conjugate-coordinate (S.merid S.north i) j = S1.loop (~ i ∨ ~ j)
conjugate-coordinate (S.merid S.south i) j = S1.loop (i ∧ ~ j)

conjugate-generator : cong conjugate generator ≡ sym generator
conjugate-generator = cong-∙ conjugate (S.merid S.north) (sym (S.merid S.south))
  ∙ sym (symDistr (S.merid S.north) (sym (S.merid S.south)))

multiply : C → C → C
multiply x y = decode (encode x S1.· encode y)
multiply-coordinate : (x y : C) → encode (multiply x y) ≡ encode x S1.· encode y
multiply-coordinate x y = Iso.sec circle-iso (encode x S1.· encode y)
unit-left : (x : C) → multiply C-point x ≡ x
unit-left = Iso.ret circle-iso
unit-right : (x : C) → multiply x C-point ≡ x
unit-right x = cong decode (Sn.rUnitS¹ (encode x)) ∙ Iso.ret circle-iso x

associate : (x y z : C) → multiply (multiply x y) z ≡ multiply x (multiply y z)
associate x y z = cong decode
  (cong (S1._· encode z) (multiply-coordinate x y)
    ∙ sym (Sn.assocS¹ (encode x) (encode y) (encode z))
    ∙ cong (encode x S1.·_) (sym (multiply-coordinate y z)))

private
  circle-inverse : (x : S1.S¹) → S1.invLooper x S1.· x ≡ S1.base
  circle-inverse x = sym (cong (S1._· x) (Sn.rUnitS¹ (S1.invLooper x)))
    ∙ S1.rotInv-2 S1.base x

conjugate-inverse : (x : C) → multiply (conjugate x) x ≡ C-point
conjugate-inverse x = cong decode
  (cong (S1._· encode x) (conjugate-coordinate x) ∙ circle-inverse (encode x))

conjugate-product : (x y : C) → conjugate (multiply x y) ≡ multiply (conjugate y) (conjugate x)
conjugate-product x y = isoFunInjective circle-iso _ _
  (conjugate-coordinate (multiply x y)
    ∙ cong S1.invLooper (multiply-coordinate x y)
    ∙ Sn.invLooperDistr (encode x) (encode y)
    ∙ Sn.commS¹ (S1.invLooper (encode x)) (S1.invLooper (encode y))
    ∙ cong₂ S1._·_ (sym (conjugate-coordinate y)) (sym (conjugate-coordinate x))
    ∙ sym (multiply-coordinate (conjugate y) (conjugate x)))

factor-negative : (x y : C) → multiply x (negative y) ≡ negative (multiply x y)
factor-negative x y = cong (multiply x) (negative-identity y) ∙ sym (negative-identity (multiply x y))

circle-imaginaroid : CD.Imaginaroid Real
circle-imaginaroid .CD.Imaginaroid.reflect = real-negative
circle-imaginaroid .CD.Imaginaroid.reflect-involutive = S.invSusp²
circle-imaginaroid .CD.Imaginaroid.multiply = multiply
circle-imaginaroid .CD.Imaginaroid.unit-left = unit-left
circle-imaginaroid .CD.Imaginaroid.unit-right = unit-right
circle-imaginaroid .CD.Imaginaroid.factor-negative = factor-negative
circle-imaginaroid .CD.Imaginaroid.conjugate-inverse = conjugate-inverse
circle-imaginaroid .CD.Imaginaroid.conjugate-product = conjugate-product
