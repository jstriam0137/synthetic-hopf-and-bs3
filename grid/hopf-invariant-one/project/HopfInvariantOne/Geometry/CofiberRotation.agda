{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberRotation where

-- The actual cofiber of the actual quotient is suspension.  The pointed
-- equivalence is normalized so that its composite with the next quotient
-- is the specified actual cofiber connecting map, including point paths.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; merid; suspFun)
open import Cubical.HITs.Susp.Properties using (invSusp)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting; connecting∙)

private
  variable
    ℓ : Level

module Rotation {A B : Pointed ℓ} (f : A →∙ B) where
  module C = PointedArrow f
  module Q = PointedArrow C.quotient

  to-suspension : cofib (C.quotient .fst) → Susp (typ A)
  to-suspension (inl tt) = south
  to-suspension (inr (inl tt)) = north
  to-suspension (inr (inr b)) = south
  to-suspension (inr (push a i)) = merid a i
  to-suspension (push b i) = south

  private
    ambient : typ C.Cofiber → cofib (C.quotient .fst)
    ambient = inr
    inner-glue : (a : typ A) → Path (typ C.Cofiber) (inl tt) (inr (f .fst a))
    inner-glue a = push a
    outer-glue : (b : typ B) → Path (cofib (C.quotient .fst)) (inl tt) (ambient (C.quotient .fst b))
    outer-glue b = push b

  from-suspension : Susp (typ A) → cofib (C.quotient .fst)
  from-suspension north = inr (inl tt)
  from-suspension south = inl tt
  from-suspension (merid a i) = (cong ambient (inner-glue a) ∙ sym (outer-glue (f .fst a))) i

  to-from : (x : Susp (typ A)) → to-suspension (from-suspension x) ≡ x
  to-from north = refl
  to-from south = refl
  to-from (merid a i) j =
    (cong-∙ to-suspension (cong ambient (inner-glue a)) (sym (outer-glue (f .fst a)))
      ∙ sym (rUnit (merid a))) j i

  from-to : (x : cofib (C.quotient .fst)) → from-suspension (to-suspension x) ≡ x
  from-to (inl tt) = refl
  from-to (inr (inl tt)) = refl
  from-to (inr (inr b)) = push b
  from-to (inr (push a i)) j =
    compPath-filler (cong ambient (inner-glue a)) (sym (outer-glue (f .fst a))) (~ j) i
  from-to (push b i) j = push b (i ∧ j)

  rotation-iso : Iso (cofib (C.quotient .fst)) (Susp (typ A))
  rotation-iso = iso to-suspension from-suspension to-from from-to

  rotation-map : cofib∙ (C.quotient .fst) →∙ Susp∙ (typ A)
  rotation-map .fst = to-suspension
  rotation-map .snd = sym (cong to-suspension (Q.quotient .snd))

  rotation-equivalence : cofib∙ (C.quotient .fst) ≃∙ Susp∙ (typ A)
  rotation-equivalence = isoToEquiv rotation-iso , rotation-map .snd

  quotient-computation : (x : typ C.Cofiber)
    → to-suspension (Q.quotient .fst x) ≡ connecting (f .fst) x
  quotient-computation (inl tt) = refl
  quotient-computation (inr b) = refl
  quotient-computation (push a i) = refl

  connecting-square : rotation-map ∘∙ Q.quotient ≡ connecting∙ (f .fst)
  connecting-square = ΣPathP (funExt quotient-computation ,
    rCancel (cong to-suspension (Q.quotient .snd)))

  inverse-map : Susp∙ (typ A) →∙ cofib∙ (C.quotient .fst)
  inverse-map = from-suspension , Q.quotient .snd

  inverse-equivalence : Susp∙ (typ A) ≃∙ cofib∙ (C.quotient .fst)
  inverse-equivalence = isoToEquiv (invIso rotation-iso) , inverse-map .snd

  next-connecting-from : (x : Susp (typ A))
    → connecting (C.quotient .fst) (from-suspension x)
      ≡ invSusp (suspFun (f .fst) x)
  next-connecting-from north = refl
  next-connecting-from south = refl
  next-connecting-from (merid a i) j =
    (cong-∙ (connecting (C.quotient .fst)) (cong ambient (inner-glue a))
       (sym (outer-glue (f .fst a)))
      ∙ sym (lUnit (sym (merid (f .fst a))))) j i
