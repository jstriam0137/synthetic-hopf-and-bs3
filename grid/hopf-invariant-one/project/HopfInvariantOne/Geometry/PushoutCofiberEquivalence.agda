{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.PushoutCofiberEquivalence where

-- The cofiber comparisons induced by the actual pushout square are
-- equivalences.  The specified push path, in the correct orientation,
-- occurs in the actual cofiber map; this strengthens a bare space iso.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (Pushout; cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (module PushoutDistr)
import HopfInvariantOne.Geometry.CofiberCounit as Cof

module Construction {ℓ : Level} {A B C : Type ℓ} (f : A → B) (g : A → C) where

  P : Type ℓ
  P = Pushout f g

  left : B → P
  left = inl

  right : C → P
  right = inr

  left-map : cofib∙ g →∙ cofib∙ left
  left-map = Cof.cofiber-map∙ g left f right (λ a → sym (push a))

  private
    left-iso : Iso (cofib g) (cofib left)
    left-iso = invIso (PushoutDistr.PushoutDistrIso (λ (_ : B) → tt) f g)

    left-agrees : Iso.fun left-iso ≡ left-map .fst
    left-agrees = funExt λ
      { (inl tt) → refl
      ; (inr c) → refl
      ; (push a i) → refl
      }

  left-equivalence : cofib∙ g ≃∙ cofib∙ left
  left-equivalence =
    (left-map .fst , subst isEquiv left-agrees (isoToIsEquiv left-iso)) , refl

  collapse : P → cofib g
  collapse x = Iso.inv left-iso (inr x)

  collapse-left : (b : B) → collapse (inl b) ≡ inl tt
  collapse-left b = refl

  collapse-right : (c : C) → collapse (inr c) ≡ inr c
  collapse-right c = refl

  collapse-glue : (a : A) → cong collapse (push a) ≡ push a
  collapse-glue a = refl

  left-quotient-square : (x : P) → left-map .fst (collapse x) ≡ inr x
  left-quotient-square x =
    sym (funExt⁻ left-agrees (collapse x)) ∙ Iso.sec left-iso (inr x)

  right-map : cofib∙ f →∙ cofib∙ right
  right-map = Cof.cofiber-map∙ f right g left (λ a → push a)

  private
    Q : Type ℓ
    Q = Pushout g f

    qleft : C → Q
    qleft = inl

    switch : Q → P
    switch (inl c) = inr c
    switch (inr b) = inl b
    switch (push a i) = push a (~ i)

    unswitch : P → Q
    unswitch (inl b) = inr b
    unswitch (inr c) = inl c
    unswitch (push a i) = push a (~ i)

    switch-ret : (x : Q) → unswitch (switch x) ≡ x
    switch-ret (inl c) = refl
    switch-ret (inr b) = refl
    switch-ret (push a i) = refl

    switch-sec : (x : P) → switch (unswitch x) ≡ x
    switch-sec (inl b) = refl
    switch-sec (inr c) = refl
    switch-sec (push a i) = refl

    switch-cofiber : cofib qleft → cofib right
    switch-cofiber (inl tt) = inl tt
    switch-cofiber (inr x) = inr (switch x)
    switch-cofiber (push c i) = push c i

    unswitch-cofiber : cofib right → cofib qleft
    unswitch-cofiber (inl tt) = inl tt
    unswitch-cofiber (inr x) = inr (unswitch x)
    unswitch-cofiber (push c i) = push c i

    switch-iso : Iso (cofib qleft) (cofib right)
    switch-iso .Iso.fun = switch-cofiber
    switch-iso .Iso.inv = unswitch-cofiber
    switch-iso .Iso.sec (inl tt) = refl
    switch-iso .Iso.sec (inr x) = cong inr (switch-sec x)
    switch-iso .Iso.sec (push c i) = refl
    switch-iso .Iso.ret (inl tt) = refl
    switch-iso .Iso.ret (inr x) = cong inr (switch-ret x)
    switch-iso .Iso.ret (push c i) = refl

    right-iso : Iso (cofib f) (cofib right)
    right-iso = compIso
      (invIso (PushoutDistr.PushoutDistrIso (λ (_ : C) → tt) g f)) switch-iso

    right-agrees : Iso.fun right-iso ≡ right-map .fst
    right-agrees = funExt λ
      { (inl tt) → refl
      ; (inr b) → refl
      ; (push a i) → λ j → cong-∙ switch-cofiber (push (g a))
          (λ k → inr (push a k)) j i
      }

  right-equivalence : cofib∙ f ≃∙ cofib∙ right
  right-equivalence =
    (right-map .fst , subst isEquiv right-agrees (isoToIsEquiv right-iso)) , refl

