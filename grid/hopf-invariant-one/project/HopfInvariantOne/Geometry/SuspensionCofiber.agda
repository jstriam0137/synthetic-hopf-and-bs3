{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SuspensionCofiber where

-- The cofiber of the suspension of any unpointed small map is pointed
-- equivalent to the suspension of its cofiber. It does not require a
-- choice of point or a path from the map's value to a fixed point.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; suspFun)
open import Cubical.HITs.Pushout.Base using
  (cofib; cofib∙; PushoutSusp; PushoutSuspIsoSusp; PushoutSusp→Susp; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (pushoutIso; pushoutIdfunEquiv)
import HopfInvariantOne.Geometry.CofiberEquivalence as Change
import HopfInvariantOne.Geometry.CofiberPushoutMap as Square

module Construction {A B : Type₀} (f : A → B) where
  private
    u : ∀ {X : Type₀} → X → Unit
    u _ = tt
    module C = Square.Construction (u {A}) u (u {B}) u f (idfun Unit) (idfun Unit)
      (λ _ → refl) (λ _ → refl)

    susp-square : (x : PushoutSusp A) → PushoutSusp→Susp (C.map x) ≡ suspFun f (PushoutSusp→Susp x)
    susp-square (inl _) = refl
    susp-square (inr _) = refl
    susp-square (push a i) j = PushoutSusp→Susp (rUnit (push (f a)) (~ j) i)

    module Q = Change.Construction C.map (suspFun f)
      (isoToEquiv PushoutSuspIsoSusp) (isoToEquiv PushoutSuspIsoSusp) susp-square

    contract : cofib (idfun Unit) ≃ Unit
    contract = invEquiv (pushoutIdfunEquiv (λ (_ : Unit) → tt))

    columns : Iso (typ C.Target) (PushoutSusp (cofib f))
    columns = pushoutIso (C.left-cofiber-map .fst) (C.right-cofiber-map .fst)
      u u (idEquiv _) contract contract (funExt λ _ → isPropUnit _ _) (funExt λ _ → isPropUnit _ _)

    middle : cofib∙ C.map ≃∙ C.Target
    middle = isoToEquiv C.cofiberPushoutIso , C.forward-base

    final : C.Target ≃∙ Susp∙ (cofib f)
    final = isoToEquiv (compIso columns PushoutSuspIsoSusp) , refl

  equivalence : cofib∙ (suspFun f) ≃∙ Susp∙ (cofib f)
  equivalence = compEquiv∙ (invEquiv∙ Q.cofiberEquiv) (compEquiv∙ middle final)
