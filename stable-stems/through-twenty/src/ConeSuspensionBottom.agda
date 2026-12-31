{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeSuspensionBottom where

-- The suspension comparison under the bottom sphere, including
-- transport from an ordinary suspension to a chosen attaching map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (compEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; Iso)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.HITs.Pushout.Base using (cofib∙; cofib; inr)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun; invSusp; invSusp²;
  suspFunComp; suspFun∙; invSuspIso)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting; connecting-natural)
open import HopfInvariantOne.Geometry.CofiberRotation using (module Rotation)
import HopfInvariantOne.Geometry.CofiberEquivalence as Change
open ST using (∣_∣₂)

private
  -- Triple rotation as in ConeSuspension, here for arbitrary arrows.
  reflect : {A B : Type₀} (f : A → B) (x : Susp A) →
    suspFun f (invSusp x) ≡ invSusp (suspFun f x)
  reflect f north = refl
  reflect f south = refl
  reflect f (merid a i) = refl

  module Step {A B : Pointed₀} (f : A →∙ B) where
    module C = PointedArrow f using (Cofiber; quotient)
    module D = PointedArrow C.quotient using (Cofiber; quotient)
    module E = PointedArrow D.quotient using (quotient)
    module F = PointedArrow E.quotient using (Cofiber; quotient)
    module U = Rotation f
      using (from-to; next-connecting-from; quotient-computation; rotation-equivalence; to-suspension)
    module V = Rotation C.quotient
    module W = Rotation D.quotient

    -- The twice-rotated inclusion represents the reflected suspension of f.
    square : (d : typ D.Cofiber) →
      invSusp (V.to-suspension (fst E.quotient d)) ≡ suspFun (fst f) (U.to-suspension d)
    square d = cong invSusp
      (V.quotient-computation d
        ∙ cong (connecting (fst C.quotient)) (sym (U.from-to d))
        ∙ U.next-connecting-from (U.to-suspension d))
      ∙ invSusp² _

    module M = Change.Construction (fst E.quotient) (suspFun (fst f))
      (fst U.rotation-equivalence) (compEquiv (fst V.rotation-equivalence) (isoToEquiv invSuspIso)) square
      using (cofiberEquiv)

    m : typ F.Cofiber → cofib (suspFun (fst f))
    m = fst (fst M.cofiberEquiv)

    abstract
      equiv : Susp∙ (typ C.Cofiber) ≃∙ cofib∙ (suspFun (fst f))
      equiv = compEquiv∙ W.inverse-equivalence M.cofiberEquiv

      bottom : (x : Susp (typ B)) →
        fst (fst equiv) (suspFun (fst C.quotient) x) ≡ inr x
      bottom x = cong (m ∘ W.from-suspension) (sym side)
        ∙ cong m (W.from-to z)
        ∙ cong inc
            (cong invSusp (V.to-from (invSusp x)) ∙ invSusp² x)
        where
        inc : Susp (typ B) → cofib (suspFun (fst f))
        inc = inr
        z : typ F.Cofiber
        z = fst F.quotient (V.from-suspension (invSusp x))

        side : W.to-suspension z ≡ suspFun (fst C.quotient) x
        side = W.quotient-computation (V.from-suspension (invSusp x))
          ∙ V.next-connecting-from (invSusp x)
          ∙ cong invSusp (reflect (fst C.quotient) x)
          ∙ invSusp² _

      top : (x : Susp (typ C.Cofiber)) →
        connecting (suspFun (fst f)) (fst (fst equiv) x) ≡ invSusp (suspFun (connecting (fst f)) x)
      top x = funExt⁻ (connecting-natural (fst E.quotient) (suspFun (fst f))
            U.to-suspension (invSusp ∘ V.to-suspension) square) (W.from-suspension x)
        ∙ cong (suspFun U.to-suspension) (W.next-connecting-from x)
        ∙ reflect U.to-suspension (suspFun (fst D.quotient) x)
        ∙ cong invSusp (sym (funExt⁻ (suspFunComp U.to-suspension (fst D.quotient)) x)
          ∙ cong (λ h → suspFun h x) (funExt U.quotient-computation))

module Under {A B : Pointed₀} (f : A →∙ B) where
  module C = PointedArrow f using (Cofiber; quotient)
  open Step f public using (bottom; equiv; top)
  X = Susp∙ (typ C.Cofiber)
  inclusion = suspFun (fst C.quotient)

  record Comparison (u : Susp (typ A) → Susp (typ B)) : Type₀ where
    field
      e : X ≃∙ cofib∙ u
      on-bottom : (x : Susp (typ B)) → fst (fst e) (inclusion x) ≡ inr x

  abstract
    along : (h : Susp∙ (typ A) →∙ Susp∙ (typ B)) →
      ∣ suspFun∙ (fst f) ∣₂ ≡ ∣ h ∣₂ → T.∥ Comparison (fst h) ∥₁
    along h p = T.map (λ t → subst Comparison (cong fst t)
      (record { e = equiv ; on-bottom = bottom })) (Iso.fun ST.PathIdTrunc₀Iso p)

  module With (u : Susp (typ A) → Susp (typ B)) (c : Comparison u) where
    open Comparison c
    back : cofib∙ u →∙ X
    back = invEq (fst e) , snd (invEquiv∙ e)

    abstract
      bottom-back : (x : Susp (typ B)) → fst back (inr x) ≡ inclusion x
      bottom-back x = cong (fst back) (sym (on-bottom x)) ∙ retEq (fst e) (inclusion x)

      nullity : {Y : Pointed₀} (v : X →∙ Y) →
        (∣ v ∣₂ ≡ ∣ const∙ X Y ∣₂) ≡ (∣ v ∘∙ back ∣₂ ≡ ∣ const∙ (cofib∙ u) Y ∣₂)
      nullity {Y} v = hPropExt (ST.squash₂ _ _) (ST.squash₂ _ _)
        (λ p → T.rec (ST.squash₂ _ _) (λ t → cong ∣_∣₂
          (constantPointed≡ (v ∘∙ back) (cong (_∘ fst back) (cong fst t)))) (Iso.fun ST.PathIdTrunc₀Iso p))
        (λ p → T.rec (ST.squash₂ _ _) (λ t → cong ∣_∣₂
          (constantPointed≡ v (funExt λ x → cong (fst v) (sym (retEq (fst e) x))
            ∙ funExt⁻ (cong fst t) (fst (fst e) x)))) (Iso.fun ST.PathIdTrunc₀Iso p))
