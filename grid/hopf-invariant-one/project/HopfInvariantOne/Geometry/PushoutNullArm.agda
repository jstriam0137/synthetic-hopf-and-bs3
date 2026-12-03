{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.PushoutNullArm where

-- Splitting an actual pointed pushout along a specified null arm. The
-- underlying equivalence sends the two actual inclusions to the quotient
-- inclusion and the unchanged wedge inclusion, respectively.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (Pushout; cofib∙; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using
  (pushoutSwitchEquiv; pushoutIso; module PushoutDistr)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)
import HopfInvariantOne.Geometry.PointedPushout as P
import HopfInvariantOne.Geometry.CofiberCounit as C

module Construction {ℓ : Level} {A B D : Pointed ℓ}
  (f : A →∙ B) (g : A →∙ D) (null : g ≡ const∙ A D) where

  private
    constant : typ A → typ D
    constant _ = pt D

    changeIso : Iso (typ (P.PointedPushout f g))
      (Pushout (f .fst) constant)
    changeIso = pushoutIso (f .fst) (g .fst) (f .fst) constant
      (idEquiv _) (idEquiv _) (idEquiv _) refl
      (funExt λ a i → null i .fst a)

    constantIso : Iso (Pushout (f .fst) constant)
      (typ (cofib∙ (f .fst) ⋁∙ₗ D))
    constantIso = compIso (equivToIso pushoutSwitchEquiv)
      (compIso (invIso (PushoutDistr.PushoutDistrIso
        (λ (_ : Unit) → pt D) (λ (_ : typ A) → tt) (f .fst)))
        (equivToIso pushoutSwitchEquiv))

  splittingIso : Iso (typ (P.PointedPushout f g))
    (typ (cofib∙ (f .fst) ⋁∙ₗ D))
  splittingIso = compIso changeIso constantIso

  forward-left : (b : typ B) → Iso.fun splittingIso (inl b) ≡ inl (inr b)
  forward-left b = refl

  forward-right : (d : typ D) → Iso.fun splittingIso (inr d) ≡ inr d
  forward-right d = refl

  private
    wedge-left : typ (cofib∙ (f .fst)) → typ (cofib∙ (f .fst) ⋁∙ₗ D)
    wedge-left = inl

    wedge-right : typ D → typ (cofib∙ (f .fst) ⋁∙ₗ D)
    wedge-right = inr

    cone-path : (a : typ A)
      → Path (typ (cofib∙ (f .fst))) (inl tt) (inr (f .fst a))
    cone-path = push

    wedge-glue : Path (typ (cofib∙ (f .fst) ⋁∙ₗ D)) (inl (inl tt)) (inr (pt D))
    wedge-glue = push tt

    Opposite : Type ℓ
    Opposite = Pushout (λ (_ : Unit) → pt D)
      (λ (_ : Unit) → pt (cofib∙ (f .fst)))

    opposite-right : typ (cofib∙ (f .fst)) → Opposite
    opposite-right = inr

    opposite-glue : Path Opposite (inl (pt D)) (inr (inl tt))
    opposite-glue = push tt

    swap : Opposite → typ (cofib∙ (f .fst) ⋁∙ₗ D)
    swap = pushoutSwitchEquiv .fst

    constant-glue : (a : typ A)
      → cong (Iso.fun constantIso) (push a)
        ≡ cong wedge-left (sym (cone-path a)) ∙ wedge-glue
    constant-glue a =
      cong (cong swap) (symDistr opposite-glue (cong opposite-right (cone-path a)))
      ∙ cong-∙ swap (sym (cong opposite-right (cone-path a))) (sym opposite-glue)

  equivalence : P.PointedPushout f g ≃∙ (cofib∙ (f .fst) ⋁∙ₗ D)
  equivalence = isoToEquiv splittingIso ,
    cong wedge-left (C.PointedArrow.quotient f .snd)

  normal-glue : (a : typ A)
    → Path (typ (cofib∙ (f .fst) ⋁∙ₗ D)) (inl (inr (f .fst a))) (inr (g .fst a))
  normal-glue a = cong wedge-left (sym (cone-path a))
    ∙ wedge-glue ∙ (λ i → inr (null (~ i) .fst a))

  forward-glue : (a : typ A)
    → cong (Iso.fun splittingIso) (push a) ≡ normal-glue a
  forward-glue a =
    cong-∙∙ (Iso.fun constantIso) refl (push a) (λ i → inr (null (~ i) .fst a))
    ∙ cong (_∙ (λ i → inr (null (~ i) .fst a))) (constant-glue a)
    ∙ sym (assoc (cong wedge-left (sym (cone-path a))) wedge-glue
        (λ i → inr (null (~ i) .fst a)))
