{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.TodaNullVariation where

-- The two indeterminacy maps for the actual Toda construction.
-- A difference of defining nullhomotopies is a loop in a pointed
-- mapping space.  Its suspension adjunct controls the change of value.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using
  (Susp; Susp∙; north; south; merid; suspFun; suspFun∙; IsoΩFunSuspFun)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HigherStems.Toda as Toda

module Adjunct (A B : Pointed₀) where
  comparison : Iso (const∙ A B ≡ const∙ A B) (Susp∙ (typ A) →∙ B)
  comparison = IsoΩFunSuspFun

  map : (const∙ A B ≡ const∙ A B) → Susp∙ (typ A) →∙ B
  map = Iso.fun comparison

  abstract
    unit : map refl ≡ const∙ (Susp∙ (typ A)) B
    unit = ΣPathP
      (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , refl)

    null-loop : (r : const∙ A B ≡ const∙ A B) →
      ST.∣ map r ∣₂ ≡ ST.∣ const∙ (Susp∙ (typ A)) B ∣₂ → PT.∥ r ≡ refl ∥₁
    null-loop r zero = PT.map
      (λ p → sym (Iso.ret comparison r)
        ∙ cong (Iso.inv comparison) (p ∙ sym unit) ∙ Iso.ret comparison refl)
      (Iso.fun ST.PathIdTrunc₀Iso zero)

private
  const-pre : {A B D : Pointed₀} (h : A →∙ B) →
    const∙ B D ∘∙ h ≡ const∙ A D
  const-pre h = ΣPathP (refl , sym (rUnit refl))

  const-post : (A : Pointed₀) {C D : Pointed₀} (f : C →∙ D) →
    f ∘∙ const∙ A C ≡ const∙ A D
  const-post A f = post∘∙ A f .snd

  cancel-difference : {X : Type₀} {x y : X} (p q : x ≡ y) →
    sym p ∙ q ≡ refl → p ≡ q
  cancel-difference p q e = rUnit p ∙ cong (p ∙_) (sym e)
    ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)

  image-difference : {X Y : Type₀} (F : X → Y) {x b : X} {c : Y}
    (t : F b ≡ c) (p q : x ≡ b) →
    sym (cong F p ∙ t) ∙ (cong F q ∙ t)
      ≡ sym t ∙ cong F (sym p ∙ q) ∙ t
  image-difference F t p q =
    cong (_∙ (cong F q ∙ t)) (symDistr (cong F p) t)
    ∙ sym (assoc (sym t) (sym (cong F p)) (cong F q ∙ t))
    ∙ cong (sym t ∙_) (assoc (sym (cong F p)) (cong F q) t)
    ∙ cong (λ r → sym t ∙ r ∙ t) (sym (cong-∙ F (sym p) q))

  image-equal : {X Y : Type₀} (F : X → Y) {x b : X} {c : Y}
    (t : F b ≡ c) (p q : x ≡ b) →
    sym t ∙ cong F (sym p ∙ q) ∙ t ≡ refl →
    cong F p ∙ t ≡ cong F q ∙ t
  image-equal F t p q e = cancel-difference (cong F p ∙ t) (cong F q ∙ t)
    (image-difference F t p q ∙ e)

  conjugation : {X : Type₀} {x y : X} (t : x ≡ y) (r : x ≡ x) →
    Square r (sym t ∙ r ∙ t) t t
  conjugation {x = x} t r = J
    (λ y t → (r : x ≡ x) → Square r (sym t ∙ r ∙ t) t t)
    (λ r → rUnit r ∙ lUnit (r ∙ refl)) t r

module Pre {A B D : Pointed₀} (h : A →∙ B) where
  private
    module Source = Adjunct B D
    module Target = Adjunct A D

  loop : (const∙ B D ≡ const∙ B D) → const∙ A D ≡ const∙ A D
  loop r = sym (const-pre h) ∙ cong (_∘∙ h) r ∙ const-pre h

  private
    at : (r : const∙ B D ≡ const∙ B D) (a : typ A) →
      (λ i → loop r i .fst a) ≡ (λ i → r i .fst (h .fst a))
    at r a = cong-∙ (λ m → m .fst a) (sym (const-pre h))
        (cong (_∘∙ h) r ∙ const-pre h)
      ∙ cong (refl ∙_)
        (cong-∙ (λ m → m .fst a) (cong (_∘∙ h) r) (const-pre h))
      ∙ sym (lUnit ((λ i → r i .fst (h .fst a)) ∙ refl))
      ∙ sym (rUnit (λ i → r i .fst (h .fst a)))

    homotopy : (r : const∙ B D ≡ const∙ B D) (x : Susp (typ A)) →
      Target.map (loop r) .fst x ≡ Source.map r .fst (suspFun (h .fst) x)
    homotopy r north = refl
    homotopy r south = refl
    homotopy r (merid a i) j = at r a j i

  natural : (r : const∙ B D ≡ const∙ B D) →
    Target.map (loop r) ≡ Source.map r ∘∙ suspFun∙ (h .fst)
  natural r = ΣPathP (funExt (homotopy r) , rUnit refl)

module Post (A : Pointed₀) {C D : Pointed₀} (f : C →∙ D) where
  private
    module Source = Adjunct A C
    module Target = Adjunct A D

  loop : (const∙ A C ≡ const∙ A C) → const∙ A D ≡ const∙ A D
  loop r = sym (const-post A f) ∙ cong (f ∘∙_) r ∙ const-post A f

  private
    at : (r : const∙ A C ≡ const∙ A C) (a : typ A) →
      (λ i → loop r i .fst a)
        ≡ sym (f .snd) ∙ cong (f .fst) (λ i → r i .fst a) ∙ f .snd
    at r a = cong-∙ (λ m → m .fst a) (sym (const-post A f))
        (cong (f ∘∙_) r ∙ const-post A f)
      ∙ cong (sym (f .snd) ∙_)
        (cong-∙ (λ m → m .fst a) (cong (f ∘∙_) r) (const-post A f))

    square : (r : const∙ A C ≡ const∙ A C) (a : typ A) →
      Square (cong (f .fst) (λ i → r i .fst a))
        (λ i → loop r i .fst a) (f .snd) (f .snd)
    square r a = subst
      (λ v → Square (cong (f .fst) (λ i → r i .fst a)) v (f .snd) (f .snd))
      (sym (at r a)) (conjugation (f .snd) (cong (f .fst) (λ i → r i .fst a)))

    homotopy : (r : const∙ A C ≡ const∙ A C) (x : Susp (typ A)) →
      f .fst (Source.map r .fst x) ≡ Target.map (loop r) .fst x
    homotopy r north = f .snd
    homotopy r south = f .snd
    homotopy r (merid a i) j = square r a j i

  natural : (r : const∙ A C ≡ const∙ A C) →
    f ∘∙ Source.map r ≡ Target.map (loop r)
  natural r = ΣPathP (funExt (homotopy r) ,
    (sym (lUnit (f .snd)) ◁ λ i j → f .snd (i ∨ j)))

module For {A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) where
  module Bracket = Toda.Bracket f g h
  private
    module L = Adjunct B D
    module R = Adjunct A C
    module T = Adjunct A D

  left-difference : Bracket.LeftNull → Bracket.LeftNull → Susp∙ (typ B) →∙ D
  left-difference p p′ = L.map (sym p ∙ p′)

  right-difference : Bracket.RightNull → Bracket.RightNull → Susp∙ (typ A) →∙ C
  right-difference q q′ = R.map (sym q ∙ q′)

  private
    pull : Bracket.LeftNull → (f ∘∙ g) ∘∙ h ≡ const∙ A D
    pull p = cong (_∘∙ h) p ∙ const-pre h

    push : Bracket.RightNull → f ∘∙ (g ∘∙ h) ≡ const∙ A D
    push q = cong (f ∘∙_) q ∙ const-post A f

    pull-at : (p : Bracket.LeftNull) (a : typ A) →
      (λ i → pull p i .fst a) ≡ (λ i → p i .fst (h .fst a))
    pull-at p a = cong-∙ (λ m → m .fst a) (cong (_∘∙ h) p) (const-pre h)
      ∙ sym (rUnit (λ i → p i .fst (h .fst a)))

    push-at : (q : Bracket.RightNull) (a : typ A) →
      (λ i → push q i .fst a) ≡ cong (f .fst) (λ i → q i .fst a) ∙ f .snd
    push-at q a = cong-∙ (λ m → m .fst a) (cong (f ∘∙_) q) (const-post A f)

    left-equal : (p p′ : Bracket.LeftNull) (q : Bracket.RightNull) → pull p ≡ pull p′ →
      Bracket.representative p q ≡ Bracket.representative p′ q
    left-equal p p′ q e = ΣPathP (funExt homotopy , refl)
      where
      loops : (a : typ A) → Bracket.loop p q a ≡ Bracket.loop p′ q a
      loops a = cong (λ v → sym v ∙ cong (f .fst) (λ i → q i .fst a) ∙ f .snd)
        (sym (pull-at p a) ∙ cong (λ t i → t i .fst a) e ∙ pull-at p′ a)
      homotopy : (x : Susp (typ A)) →
        Bracket.representative p q .fst x ≡ Bracket.representative p′ q .fst x
      homotopy north = refl
      homotopy south = refl
      homotopy (merid a i) j = loops a j i

    right-equal : (p : Bracket.LeftNull) (q q′ : Bracket.RightNull) → push q ≡ push q′ →
      Bracket.representative p q ≡ Bracket.representative p q′
    right-equal p q q′ e = ΣPathP (funExt homotopy , refl)
      where
      loops : (a : typ A) → Bracket.loop p q a ≡ Bracket.loop p q′ a
      loops a = cong (sym (λ i → p i .fst (h .fst a)) ∙_)
        (sym (push-at q a) ∙ cong (λ t i → t i .fst a) e ∙ push-at q′ a)
      homotopy : (x : Susp (typ A)) →
        Bracket.representative p q .fst x ≡ Bracket.representative p q′ .fst x
      homotopy north = refl
      homotopy south = refl
      homotopy (merid a i) j = loops a j i

  abstract
    left-variation : (p p′ : Bracket.LeftNull) (q : Bracket.RightNull) →
      ST.∣ left-difference p p′ ∘∙ suspFun∙ (h .fst) ∣₂
        ≡ ST.∣ const∙ (Susp∙ (typ A)) D ∣₂ →
      Bracket.value (p , q) ≡ Bracket.value (p′ , q)
    left-variation p p′ q zero = PT.rec (ST.squash₂ _ _)
      (λ e → cong ST.∣_∣₂ (left-equal p p′ q (image-equal (_∘∙ h) (const-pre h) p p′ e)))
      (T.null-loop (Pre.loop h (sym p ∙ p′))
        (cong ST.∣_∣₂ (Pre.natural h (sym p ∙ p′)) ∙ zero))

    right-variation : (p : Bracket.LeftNull) (q q′ : Bracket.RightNull) →
      ST.∣ f ∘∙ right-difference q q′ ∣₂
        ≡ ST.∣ const∙ (Susp∙ (typ A)) D ∣₂ →
      Bracket.value (p , q) ≡ Bracket.value (p , q′)
    right-variation p q q′ zero = PT.rec (ST.squash₂ _ _)
      (λ e → cong ST.∣_∣₂ (right-equal p q q′ (image-equal (f ∘∙_) (const-post A f) q q′ e)))
      (T.null-loop (Post.loop A f (sym q ∙ q′))
        (cong ST.∣_∣₂ (sym (Post.natural A f (sym q ∙ q′))) ∙ zero))

    independent :
      ((u : Susp∙ (typ B) →∙ D) → ST.∣ u ∘∙ suspFun∙ (h .fst) ∣₂
        ≡ ST.∣ const∙ (Susp∙ (typ A)) D ∣₂) →
      ((v : Susp∙ (typ A) →∙ C) → ST.∣ f ∘∙ v ∣₂
        ≡ ST.∣ const∙ (Susp∙ (typ A)) D ∣₂) → Bracket.Independent
    independent pre post (p , q) (p′ , q′) =
      left-variation p p′ q (pre (left-difference p p′))
      ∙ right-variation p′ q q′ (post (right-difference q q′))

-- Endpoint replacement preserves the class while transporting the actual
-- left nullhomotopy.  Mere class equality suffices for membership.
module ReplaceLeft {A B C D : Pointed₀}
  {f f′ : C →∙ D} (g : B →∙ C) (h : A →∙ B) (path : f ≡ f′) where
  module Source = Toda.Bracket f g h
  module Target = Toda.Bracket f′ g h

  left-null : Source.LeftNull → Target.LeftNull
  left-null p = subst (λ u → u ∘∙ g ≡ const∙ B D) path p

  representative-natural : (p : Source.LeftNull) (q : Source.RightNull) →
    Source.representative p q ≡ Target.representative (left-null p) q
  representative-natural p q i = Toda.Bracket.representative (path i) g h
    (subst-filler (λ u → u ∘∙ g ≡ const∙ B D) path p i) q

  member : (x : Source.Classes) → Source.Member x → Target.Member x
  member x = PT.map λ { ((p , q) , e) →
    (left-null p , q) , sym (cong ST.∣_∣₂ (representative-natural p q)) ∙ e }

module SameLeftClass {A B C D : Pointed₀}
  (f f′ : C →∙ D) (g : B →∙ C) (h : A →∙ B) where
  module Source = Toda.Bracket f g h
  module Target = Toda.Bracket f′ g h

  member : ST.∣ f ∣₂ ≡ ST.∣ f′ ∣₂ → (x : Source.Classes) → Source.Member x → Target.Member x
  member path x m = PT.rec PT.squash₁
    (λ p → ReplaceLeft.member g h p x m) (Iso.fun ST.PathIdTrunc₀Iso path)
