{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.CofiberPushoutConnectingCoordinates where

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
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
import HopfInvariantOne.Geometry.CofiberPushoutMap as Raw

module At {ℓ : Level} {A B C A' B' C' : Type ℓ}
  (f : A → B) (g : A → C) (f' : A' → B') (g' : A' → C')
  (a : A → A') (b : B → B') (c : C → C')
  (left-square : (x : A) → b (f x) ≡ f' (a x))
  (right-square : (x : A) → c (g x) ≡ g' (a x)) where

  module M = Raw.Construction f g f' g' a b c left-square right-square
  open M using (map; left-cofiber-map; right-cofiber-map; Target)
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

    build : (f3□ diagram ≡ map) → (f□1 diagram ≡ left-cofiber-map .fst) → (f□3 diagram ≡ right-cofiber-map .fst) → Iso (cofib map) (typ Target)
    build r l k = compIso (invIso (pushoutIso (f1□ diagram) (f3□ diagram) (λ _ → tt) map (idEquiv _) topEquiv (idEquiv _) (funExt λ _ → isPropUnit _ _) r))
      (compIso (invIso (3x3-Iso diagram)) (pushoutIso (f□1 diagram) (f□3 diagram) (left-cofiber-map .fst) (right-cofiber-map .fst) (idEquiv _) (idEquiv _) (idEquiv _) l k))
    Pads = (f3□ diagram ≡ map) × ((f□1 diagram ≡ left-cofiber-map .fst) × (f□3 diagram ≡ right-cofiber-map .fst))
    native : Σ[ u ∈ Pads ] (build (u .fst) (u .snd .fst) (u .snd .snd) ≡ M.cofiberPushoutIso)
    native = _ , refl
    lp : native .fst .snd .fst ≡ column-left
    lp i j (inl tt) = f□1 diagram (inl tt)
    lp i j (inr x) = f□1 diagram (inr x)
    lp i j (push a t) = f□1 diagram (push a t)
    rp : native .fst .snd .snd ≡ column-right
    rp i j (inl tt) = f□3 diagram (inl tt)
    rp i j (inr x) = f□3 diagram (inr x)
    rp i j (push a t) = f□3 diagram (push a t)
    row : native .fst .fst ≡ row-map
    row i j (inl x) = f3□ diagram (inl x)
    row i j (inr x) = f3□ diagram (inr x)
    row i j (push a t) = f3□ diagram (push a t)
    identify : M.cofiberPushoutIso ≡ build row-map column-left column-right
    identify = sym (native .snd) ∙ (λ i → build (row i) (lp i) (rp i))
  Span = Pushout f g

  observe : A○□ diagram → Susp Span
  observe (inl _) = north
  observe (inr _) = south
  observe (push x i) = merid x i

  private
    rows : (x : A○□ diagram) → Cof.connecting map (Iso.fun rowsIso x) ≡ observe x
    rows (inl _) = refl
    rows (inr _) = refl
    rows (push x i) j = Cof.connecting map (doubleCompPath-filler refl (push x) refl (~ j) i)

  private
    il : A□0 diagram → A□○ diagram
    il = inl
    ir : A□4 diagram → A□○ diagram
    ir = inr
    seam : (z : A□2 diagram) → il (f□1 diagram z) ≡ ir (f□3 diagram z)
    seam = push
    inverse : typ Target → A□○ diagram
    inverse (inl x) = il x
    inverse (inr x) = ir x
    inverse (push z i) = ((λ t → il (column-left (~ t) z)) ∙∙ seam z ∙∙ (λ t → ir (column-right t z))) i
    straight : {K : Type ℓ} {x y : K} (p : x ≡ y) → refl ∙∙ p ∙∙ refl ≡ p
    straight p t j = doubleCompPath-filler refl p refl (~ t) j
    fixed : (z : A□2 diagram) → cong (λ k → inverse (Iso.fun columnsIso k)) (seam z) ≡ seam z
    fixed (inl tt) = cong (cong inverse) (straight (push (inl tt))) ∙ straight (seam (inl tt))
    fixed (inr x) = cong (cong inverse) (straight (push (inr x))) ∙ straight (seam (inr x))
    fixed (push x s) = cong (cong inverse) (straight (push (push x s))) ∙ straight (seam (push x s))
    undo : (z : A□○ diagram) → inverse (Iso.fun columnsIso z) ≡ z
    undo (inl _) = refl
    undo (inr _) = refl
    undo (push z i) j = fixed z j i
    read : A□○ diagram → Susp Span
    read k = observe (A□○→A○□ diagram k)

  column : typ Target → Susp Span
  column x = read (inverse x)
  apex-glue : cong column (push (inl tt)) ≡ refl
  apex-glue = cong (cong read) (straight (seam (inl tt)))
  value-glue : (x : A') → cong column (push (inr x)) ≡ refl
  value-glue x = cong (cong read) (straight (seam (inr x)))
  mixed : (x : A) (i j : I) → column (push (push x i) j) ≡ merid (push x j) i
  mixed x i j = cong read (λ t → straight (seam (push x i)) t j) ∙ (λ t → observe (forward-filler diagram x i j (~ t)))
  abstract
    computes : (x : cofib map) → Cof.connecting map x ≡ column (M.equivalence .fst .fst x)
    computes x = sym (cong (Cof.connecting map) (Iso.sec rowsIso x)) ∙ rows z
      ∙ cong observe (sym (Iso.sec (3x3-Iso diagram) z))
      ∙ cong (λ k → observe (A□○→A○□ diagram k)) (sym (undo (A○□→A□○ diagram z)))
      ∙ cong (λ e → column (Iso.fun e x)) (sym identify)
      where
      z : A○□ diagram
      z = Iso.inv rowsIso x

    left : (x : cofib b) → column (inl x) ≡ Cubical.HITs.Susp.Base.suspFun inl (Cof.connecting b x)
    left (inl tt) = refl
    left (inr _) = refl
    left (push _ _) = refl
    right : (x : cofib c) → column (inr x) ≡ Cubical.HITs.Susp.Base.suspFun inr (Cof.connecting c x)
    right (inl tt) = refl
    right (inr _) = refl
    right (push _ _) = refl
