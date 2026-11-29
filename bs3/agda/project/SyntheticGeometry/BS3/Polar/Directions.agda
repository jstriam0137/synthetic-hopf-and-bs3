{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.Directions where

open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∥_∥_; ∣_∣ₕ)
open import Cubical.HITs.Susp
import Cubical.HITs.Join as Join
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets; two-point-origin)
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.AxisFrames as Frames
open import SyntheticGeometry.BS3.Polar.CircleTruncation
open import SyntheticGeometry.BS3.Polar.Base
open import SyntheticGeometry.BS3.Polar.PlaneCofiber using (Square)

Direction : (b : polar-base) → polar-sphere b → Type₀
Direction b = Frames.Intrinsic.Direction (polar-antipode b)

square-circle : (T : TwoPointSets) → CircleModel (Square T)
square-circle T = PT.map
  (λ e → compEquiv (isoToEquiv (Join.Iso→joinIso (equivToIso e) (equivToIso e)))
    (compEquiv (invEquiv Susp≃joinBool) (invEquiv S¹≃SuspBool))) (T .snd)

exchange-axis : (T : TwoPointSets)
  → Join.join (T .fst) (Susp (T .fst)) ≃ Susp (Square T)
exchange-axis T = compEquiv
  (isoToEquiv (Join.Iso→joinIso (idIso {A = T .fst}) Susp-iso-joinBool))
  (compEquiv (invEquiv Join.joinAssocDirect) (invEquiv Susp≃joinBool))

poles-direction : (T : TwoPointSets)
  → Path (∥ Join.join (T .fst) (Susp (T .fst)) ∥ 4)
      ∣ Join.inr north ∣ₕ ∣ Join.inr south ∣ₕ ≃ Square T
poles-direction T = compEquiv
  (congEquiv (isoToEquiv (Trunc.mapCompIso (equivToIso (exchange-axis T)))))
  (invEquiv (equator-at-poles (Square T) (square-circle T)))

direction-at-mark : (T : TwoPointSets)
  → Direction (T , polar-point T) (Join.inr refl) ≃ Square T
direction-at-mark T = compEquiv (compPathlEquiv north-path)
  (compEquiv (compPathrEquiv south-path)
    (compEquiv (invEquiv (congEquiv trunc-radius)) (poles-direction T)))
  where
  radius-join : Join.join (T .fst) (polar-origin T) ≃ polar-sphere (T , polar-point T)
  radius-join = isoToEquiv
    (Join.Iso→joinIso (idIso {A = T .fst}) (equivToIso (polar-radius T .fst)))

  trunc-radius = isoToEquiv (Trunc.mapCompIso {n = 4} (equivToIso radius-join))

  north-path : ∣ radius-join .fst (Join.inr north) ∣ₕ ≡ ∣ Join.inr refl ∣ₕ
  north-path = cong (λ p → ∣_∣ₕ {n = 4} (Join.inr {A = T .fst} p)) (polar-radius T .snd)

  south-path : ∣_∣ₕ {n = 4} (Join.inr (polar-halfturn T ∙ refl))
    ≡ ∣ radius-join .fst (Join.inr south) ∣ₕ
  south-path = cong (λ p → ∣_∣ₕ {n = 4} (Join.inr {A = T .fst} p)) (sym (rUnit (polar-halfturn T)))

left-fibre : (k : polar-coeff two-point-origin)
  → Direction (two-point-origin , k) (Join.inl true)
    ≃ polar-circle (two-point-origin , k)
left-fibre k = compEquiv (compPathrEquiv flip-path)
  (compEquiv (congEquiv trunc-suspension)
    (invEquiv (equator-at-poles C (polar-circle-model b))))
  where
  b = two-point-origin , k
  C = polar-circle b

  join-suspension : Join.join Bool C ≃ Susp C
  join-suspension = compEquiv (isoToEquiv Join.join-comm) (invEquiv Susp≃joinBool)

  trunc-suspension = isoToEquiv (Trunc.mapCompIso {n = 4} (equivToIso join-suspension))

  flip-path : ∣_∣ₕ {n = 4} (Join.inl (polar-swap two-point-origin .fst true))
    ≡ ∣ Join.inl false ∣ₕ
  flip-path = cong (λ x → ∣_∣ₕ {n = 4} (Join.inl {B = C} x))
    (Two.flip-bool (two-point-origin .snd) true)
