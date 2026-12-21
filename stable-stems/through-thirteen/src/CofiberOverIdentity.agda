{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CofiberOverIdentity where

-- A square with the identity on the codomain has total cofiber
-- Σ(cofib a). Both outside columns in the 3×3 pushout are contractible.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; compIso)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.Pushout.Base using
  (cofib; cofib∙; PushoutSusp; PushoutSuspIsoSusp; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (pushoutIso; pushoutIdfunEquiv)
open import HopfInvariantOne.Geometry.CofiberCounit using (cofiber-map∙)
import HopfInvariantOne.Geometry.CofiberPushoutMap as Square

path : {A B : Pointed₀} → A ≃∙ B → A ≡ B
path (e , p) = ua∙ e p

module Along {X Y B : Type₀} (f : X → B) (g : Y → B) (a : X → Y)
    (p : (x : X) → f x ≡ g (a x)) where
  map : cofib∙ f →∙ cofib∙ g
  map = cofiber-map∙ f g a (idfun B) p

  private
    u : {A : Type₀} → A → Unit
    u _ = tt
    module C = Square.Construction u f u g a (idfun Unit) (idfun B) (λ _ → refl) p

    same : C.map ≡ fst map
    same = funExt λ { (inl tt) → refl ; (inr b) → refl ; (push x i) → refl }

    collapse : (A : Type₀) → cofib (idfun A) ≃ Unit
    collapse A = invEquiv (pushoutIdfunEquiv (u {A}))

    columns : Iso (typ C.Target) (PushoutSusp (cofib a))
    columns = pushoutIso (fst C.left-cofiber-map) (fst C.right-cofiber-map)
      u u (idEquiv _) (collapse Unit) (collapse B)
        (funExt λ _ → isPropUnit _ _) (funExt λ _ → isPropUnit _ _)

    target : C.Target ≃∙ Susp∙ (cofib a)
    target = isoToEquiv (compIso columns PushoutSuspIsoSusp) , refl

  abstract
    identify : cofib∙ (fst map) ≡ Susp∙ (cofib a)
    identify = sym (cong cofib∙ same) ∙ path C.equivalence ∙ path target
