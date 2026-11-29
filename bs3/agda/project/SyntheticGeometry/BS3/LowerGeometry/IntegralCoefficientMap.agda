{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.IntegralCoefficientMap where

-- The actual integral two-type realizes every chosen double-loop value.
-- The coefficient coordinate and the map are calibrated on the literal
-- suspension of the native circle, including all base point paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (pos)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.S1 as C
import Cubical.HITs.Susp as S
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘; Ω≃∙; Ω≃∙pres∙)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import SyntheticGeometry.Cellular.LowerOrbit.RealizeLoopTransfer using (loop-group)
open import SyntheticGeometry.BS3.LowerGeometry.DoubleLoopTransport using (Double; carry; carry-refl)
import SyntheticGeometry.Cellular.CirclePairing as Circle
import SyntheticGeometry.BS3.LowerGeometry.SpinKernel as K

Coefficient : Group ℓ-zero
Coefficient = loop-group ((K.point ≡ K.point) , refl) (K.K-level K.point K.point)

circle-model : (C.S¹ , C.base) ≃∙ ((K.point ≡ K.point) , refl)
circle-model = K.loop-circle , K.loop-circle-point

abstract
  integers : GroupIso ℤGroup Coefficient
  integers = compGroupIso {H = loop-group (C.S¹ , C.base) C.isGroupoidS¹}
    (invIso C.ΩS¹Isoℤ , makeIsGroupHom (λ n m → sym (C.intLoop-hom n m)))
    (equivToIso (Ω≃∙ circle-model .fst) , makeIsGroupHom (Ω≃∙pres∙ circle-model))

  generator-readback : Iso.fun (integers .fst) (pos 1)
    ≡ Ω→ (K.loop-circle .fst , K.loop-circle-point) .fst C.loop
  generator-readback = cong (Ω→ (K.loop-circle .fst , K.loop-circle-point) .fst)
    (sym (lUnit C.loop))

module Realize {ℓ : Level} (Y : Pointed ℓ) (level-Y : isOfHLevel 4 (typ Y))
  (v : Double (pt Y)) where
  raw : S.Susp C.S¹ → typ Y
  raw S.north = pt Y
  raw S.south = pt Y
  raw (S.merid x i) = Circle.wave v x i
  map : K.K → typ Y
  map = Tr.rec level-Y raw
  pointed : (K.K , K.point) →∙ Y
  pointed = map , refl

  private
    circle-pointed : (C.S¹ , C.base) →∙ ((K.point ≡ K.point) , refl)
    circle-pointed = K.loop-circle .fst , K.loop-circle-point
    on-loops : ((K.point ≡ K.point) , refl) →∙ Ω Y
    on-loops = cong map , refl
    composite : (C.S¹ , C.base) →∙ Ω Y
    composite = on-loops ∘∙ circle-pointed
    wave : (C.S¹ , C.base) →∙ Ω Y
    wave = Circle.wave v , refl
    natural : (x : C.S¹) → composite .fst x ≡ wave .fst x
    natural x = cong-∙ map (cong Tr.∣_∣ (S.merid x)) (sym (cong Tr.∣_∣ (S.merid C.base)))
      ∙ sym (rUnit (Circle.wave v x))
    pointed-natural : composite ≡ wave
    pointed-natural = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt natural)
    composite-loop : Ω→ composite .fst C.loop ≡ v
    composite-loop = cong (λ h → Ω→ h .fst C.loop) pointed-natural ∙ sym (rUnit v)
    loop-value : cong (cong map) (Ω→ circle-pointed .fst C.loop) ≡ v
    loop-value = rUnit _ ∙ sym (Ω→∘ on-loops circle-pointed C.loop) ∙ composite-loop

  generator-value : cong (cong map) (Iso.fun (integers .fst) (pos 1)) ≡ v
  generator-value = cong (cong (cong map)) generator-readback ∙ loop-value

  transported-value : carry (pointed .snd) (cong (cong map) (Iso.fun (integers .fst) (pos 1))) ≡ v
  transported-value = carry-refl _ ∙ generator-value
