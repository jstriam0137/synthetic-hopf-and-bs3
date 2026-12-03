{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberPushoutMap where

-- Actual cofibers commute with a specified pushout map. The target span
-- consists of the actual cofiber maps for the two supplied squares.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.HITs.Pushout.Base using (Pushout; Pushout→; cofib; cofib∙; inl; inr; push)
open import Cubical.HITs.Pushout.Properties using (3x3-span; pushoutIso; pushoutIdfunEquiv)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.PointedPushout as P

module Construction {ℓ : Level} {A B C A' B' C' : Type ℓ}
  (f : A → B) (g : A → C) (f' : A' → B') (g' : A' → C')
  (a : A → A') (b : B → B') (c : C → C')
  (left-square : (x : A) → b (f x) ≡ f' (a x))
  (right-square : (x : A) → c (g x) ≡ g' (a x)) where

  map : Pushout f g → Pushout f' g'
  map = Pushout→ f g f' g' a b c (funExt left-square) (funExt right-square)

  left-cofiber-map : cofib∙ a →∙ cofib∙ b
  left-cofiber-map = Cof.cofiber-map∙ a b f f' (λ x → sym (left-square x))

  right-cofiber-map : cofib∙ a →∙ cofib∙ c
  right-cofiber-map = Cof.cofiber-map∙ a c g g' (λ x → sym (right-square x))

  Target : Pointed ℓ
  Target = P.PointedPushout left-cofiber-map right-cofiber-map

  private
    open 3x3-span

    diagram : 3x3-span
    diagram .A00 = Unit
    diagram .A02 = Unit
    diagram .A04 = Unit
    diagram .A20 = B
    diagram .A22 = A
    diagram .A24 = C
    diagram .A40 = B'
    diagram .A42 = A'
    diagram .A44 = C'
    diagram .f10 _ = tt
    diagram .f12 _ = tt
    diagram .f14 _ = tt
    diagram .f30 = b
    diagram .f32 = a
    diagram .f34 = c
    diagram .f01 = idfun Unit
    diagram .f21 = f
    diagram .f41 = f'
    diagram .f03 = idfun Unit
    diagram .f23 = g
    diagram .f43 = g'
    diagram .H11 _ = refl
    diagram .H13 _ = refl
    diagram .H31 x = sym (left-square x)
    diagram .H33 x = sym (right-square x)

    topEquiv : A0□ diagram ≃ Unit
    topEquiv = invEquiv (pushoutIdfunEquiv (idfun Unit))

    row-map : f3□ diagram ≡ map
    row-map = funExt λ
      { (inl x) → refl ; (inr x) → refl ; (push x k) → refl }

    rowsIso : Iso (A○□ diagram) (cofib map)
    rowsIso = pushoutIso (f1□ diagram) (f3□ diagram) (λ _ → tt) map
      (idEquiv _) topEquiv (idEquiv _)
      (funExt λ _ → isPropUnit _ _) row-map

    column-left : f□1 diagram ≡ left-cofiber-map .fst
    column-left = funExt λ
      { (inl tt) → refl ; (inr x) → refl ; (push x k) → refl }

    column-right : f□3 diagram ≡ right-cofiber-map .fst
    column-right = funExt λ
      { (inl tt) → refl ; (inr x) → refl ; (push x k) → refl }

    columnsIso : Iso (A□○ diagram) (typ Target)
    columnsIso = pushoutIso (f□1 diagram) (f□3 diagram)
      (left-cofiber-map .fst) (right-cofiber-map .fst)
      (idEquiv _) (idEquiv _) (idEquiv _) column-left column-right

  cofiberPushoutIso : Iso (cofib map) (typ Target)
  cofiberPushoutIso = compIso (invIso rowsIso)
    (compIso (invIso (3x3-Iso diagram)) columnsIso)

  forward-base : Iso.fun cofiberPushoutIso (inl tt) ≡ pt Target
  forward-base = cong (Iso.fun columnsIso ∘ Iso.inv (3x3-Iso diagram))
    (Iso.ret rowsIso (inl (inl tt)))

  forward-left : (x : B') → Iso.fun cofiberPushoutIso (inr (inl x)) ≡ inl (inr x)
  forward-left x = cong (Iso.fun columnsIso ∘ Iso.inv (3x3-Iso diagram))
    (Iso.ret rowsIso (inr (inl x)))

  forward-right : (x : C') → Iso.fun cofiberPushoutIso (inr (inr x)) ≡ inr (inr x)
  forward-right x = cong (Iso.fun columnsIso ∘ Iso.inv (3x3-Iso diagram))
    (Iso.ret rowsIso (inr (inr x)))

  equivalence : cofib∙ map ≃∙ Target
  equivalence = isoToEquiv cofiberPushoutIso , forward-base

  -- This is the entire ambient map, including the push paths. It is
  -- stronger than the two separate constructor formulas above.
  ambient : Pushout f' g' → typ Target
  ambient (inl x) = inl (inr x)
  ambient (inr x) = inr (inr x)
  ambient (push x i) = push (inr x) i

  private
    ambient-glue : (x : A')
      → Path (typ Target) (inl (inr (f' x))) (inr (inr (g' x)))
    ambient-glue x = push (inr x)

    columns-ambient : (x : Pushout f' g')
      → Iso.fun columnsIso (Iso.inv (3x3-Iso diagram) (inr x)) ≡ ambient x
    columns-ambient (inl x) = refl
    columns-ambient (inr x) = refl
    columns-ambient (push x i) j = sym (rUnit (ambient-glue x)) j i

  forward-ambient : (x : Pushout f' g')
    → Iso.fun cofiberPushoutIso (inr x) ≡ ambient x
  forward-ambient x =
    cong (Iso.fun columnsIso ∘ Iso.inv (3x3-Iso diagram))
      (Iso.ret rowsIso (inr x)) ∙ columns-ambient x


  private
    D-cone : A○□ diagram → typ Target
    D-cone = Iso.fun columnsIso ∘ Iso.inv (3x3-Iso diagram)
    F-cone : cofib map → typ Target
    F-cone = Iso.fun cofiberPushoutIso

  -- Changing from the original apex in the left arm to the original
  -- apex in the right arm keeps its path in the pushout.
  right-apex : F-cone (inl tt) ≡ inr (inl tt)
  right-apex = cong D-cone (Iso.ret rowsIso (inl (inr tt)))

  module LeftCone (y : B) where
    point : Pushout f g
    point = inl y
    p : Path (A○□ diagram) (inl (inl tt)) (inr (inl (b y)))
    p = push point
    normalize : cong (Iso.fun rowsIso) p ≡ push point
    normalize = sym (rUnit (push point))

    inner : Path (cofib b) (inl tt) (inr (b y))
    inner = push y
    include-arm : cofib b → typ Target
    include-arm = inl
    presented : Path (typ Target) (inl (inl tt)) (inl (inr (b y)))
    presented = cong include-arm inner

    face : PathP (λ t → forward-base t ≡ forward-left (b y) t)
      (cong F-cone (push point)) presented
    face = subst (λ q → PathP (λ t → forward-base t ≡ forward-left (b y) t)
                            (cong F-cone q) presented)
      normalize (λ t s → D-cone (Iso.ret rowsIso (p s) t))

  module RightCone (y : C) where
    point : Pushout f g
    point = inr y
    p : Path (A○□ diagram) (inl (inr tt)) (inr (inr (c y)))
    p = push point
    normalize : cong (Iso.fun rowsIso) p ≡ push point
    normalize = sym (rUnit (push point))

    inner : Path (cofib c) (inl tt) (inr (c y))
    inner = push y
    include-arm : cofib c → typ Target
    include-arm = inr
    presented : Path (typ Target) (inr (inl tt)) (inr (inr (c y)))
    presented = cong include-arm inner

    face : PathP (λ t → right-apex t ≡ forward-right (c y) t)
      (cong F-cone (push point)) presented
    face = subst (λ q → PathP (λ t → right-apex t ≡ forward-right (c y) t)
                            (cong F-cone q) presented)
      normalize (λ t s → D-cone (Iso.ret rowsIso (p s) t))
