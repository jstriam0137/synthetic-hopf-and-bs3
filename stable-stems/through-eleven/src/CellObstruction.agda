{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CellObstruction where

import Cubical.Foundations.HLevels
-- A pair of successive cells with incidence prime to the two
-- obstruction groups is invisible to maps into a loop space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; lCancel; assoc)
open import Cubical.Data.Nat using (ℕ; suc; ·-comm)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; abs)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc; rUnitℤ·)
open import StemSeven.CellCollapse using (collapse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.TorsionTransfer using (Inverse; inverse)

Null : {X Y : Type₀} → (X → Y) → Type₀
Null {X} {Y} f = T.∥ Σ[ y ∈ Y ] f ≡ (λ _ → y) ∥₁

abstract
  pointed : {X Y : Pointed₀} (f : X →∙ Y) → Null (fst f) → ∣ f ∣₂ ≡ ∣ const∙ X Y ∣₂
  pointed {X} {Y} f = T.rec (ST.squash₂ _ _) λ { (y , p) →
    cong ∣_∣₂ (change (fst f) y p (snd f)) }
    where
    change : (g : typ X → typ Y) (y : typ Y) → g ≡ (λ _ → y) →
      (q : g (pt X) ≡ pt Y) → Path (X →∙ Y) (g , q) (const∙ X Y)
    change g y p = J (λ g _ → (q : g (pt X) ≡ pt Y) →
        Path (X →∙ Y) (g , q) (const∙ X Y))
      (λ q i → (λ _ → q i) , (λ j → q (i ∨ j))) (sym p)

  free : {X Y : Pointed₀} (f : X →∙ Y) → ∣ f ∣₂ ≡ ∣ const∙ X Y ∣₂ → Null (fst f)
  free {Y = Y} f p = T.map (λ q → pt Y , cong fst q) (Iso.fun ST.PathIdTrunc₀Iso p)

Extend : {A X Y : Type₀} → (A → X) → (X → Y) → Type₀
Extend {X = X} {Y = Y} a h =
  T.∥ Σ[ g ∈ (P.cofib a → Y) ] ((x : X) → g (P.inr x) ≡ h x) ∥₁

attach : {A X Y : Type₀} (a : A → X) (h : X → Y) → Null (h ∘ a) → Extend a h
attach a h = T.map λ { (y , p) → (λ
  { (P.inl _) → y
  ; (P.inr x) → h x
  ; (P.push z i) → p (~ i) z }) , λ _ → refl }

Period : ℕ → ℕ → Pointed₀ → Type₀
Period d n X = (x : π' (suc n) X) → pos d ℤ[ π'Gr n X ]· x ≡ 1π' (suc n)

Degree : (n : ℕ) → (S₊∙ (suc n) →∙ S₊∙ (suc n)) → ℕ → Type₀
Degree n f b = Σ[ d ∈ ℤ ] Σ[ p ∈ abs d ≡ b ]
  ∣ f ∣₂ ≡ d ℤ[ π'Gr n (S₊∙ (suc n)) ]· ∣ idfun∙ _ ∣₂

module Arithmetic (G : Group₀) where
  open GroupStr (snd G) using (1g; inv)
  open GroupTheory G

  positive : (x : fst G) (d : ℤ) → d ℤ[ G ]· x ≡ 1g → pos (abs d) ℤ[ G ]· x ≡ 1g
  positive x (pos n) p = p
  positive x (negsuc n) p = sym (invInv _) ∙ cong inv (sym (ℤ·-negsuc G n x) ∙ p) ∙ inv1g

  signed : (x : fst G) (d : ℤ) → pos (abs d) ℤ[ G ]· x ≡ 1g → d ℤ[ G ]· x ≡ 1g
  signed x (pos n) p = p
  signed x (negsuc n) p = ℤ·-negsuc G n x ∙ cong inv p ∙ inv1g

  divide : (d : ℤ) (p : ℕ) → Inverse p (abs d) →
    ((x : fst G) → pos p ℤ[ G ]· x ≡ 1g) → (y : fst G) → Σ[ x ∈ fst G ] d ℤ[ G ]· x ≡ y
  divide (pos n) p (i , rule) kill y = pos i ℤ[ G ]· y ,
    sym (multiply G y n i) ∙ cong (λ j → pos j ℤ[ G ]· y) (·-comm n i)
    ∙ multiply G y i n ∙ rule G y (kill y)
  divide (negsuc n) p (i , rule) kill y = pos i ℤ[ G ]· inv y ,
    ℤ·-negsuc G n _ ∙ cong inv (sym (multiply G (inv y) (suc n) i)
      ∙ cong (λ j → pos j ℤ[ G ]· inv y) (·-comm (suc n) i)
      ∙ multiply G (inv y) i (suc n) ∙ rule G _ (kill _)) ∙ invInv y

module Incidence (n : ℕ) (u : S₊∙ (suc n) →∙ S₊∙ (suc n)) (m : ℕ) (deg : Degree n u m) where
  private
    d = fst deg
    module At (Y : Pointed₀) where
      G = π'Gr n Y
      abstract
        action : (f : S₊∙ (suc n) →∙ Y) → ∣ f ∘∙ u ∣₂ ≡ d ℤ[ G ]· ∣ f ∣₂
        action f = cong (fst (π'∘∙Hom n f)) (snd (snd deg))
          ∙ homPresℤ· (π'∘∙Hom n f) ∣ idfun∙ _ ∣₂ d
          ∙ cong (d ℤ[ G ]·_) (cong ∣_∣₂ (∘∙-idˡ f))
  abstract
    kill : {Y : Pointed₀} (f : S₊∙ (suc n) →∙ Y) →
      pos m ℤ[ π'Gr n Y ]· ∣ f ∣₂ ≡ 1π' (suc n) → Null (fst f ∘ fst u)
    kill {Y} f q = free (f ∘∙ u) (At.action Y f ∙ Arithmetic.signed (At.G Y) _ d
      (cong (λ j → pos j ℤ[ At.G Y ]· ∣ f ∣₂) (fst (snd deg)) ∙ q))

    reflect : {Y : Pointed₀} (p : ℕ) → Inverse p m → Period p n Y →
      (f : S₊∙ (suc n) →∙ Y) → Null (fst f ∘ fst u) → Null (fst f)
    reflect {Y} p (i , r) e f q = free f (sym (r G _ (e _))
      ∙ cong (pos i ℤ[ G ]·_) (cong (λ j → pos j ℤ[ G ]· ∣ f ∣₂) (sym (fst (snd deg)))
        ∙ Arithmetic.positive G _ d (sym (At.action Y f) ∙ pointed (f ∘∙ u) q))
      ∙ rUnitℤ· G (pos i))
      where
      G : Group₀
      G = At.G Y

    onto : {Y : Pointed₀} (p : ℕ) → Inverse p m → Period p n Y →
      (f : S₊∙ (suc n) →∙ Y) → T.∥ Σ[ g ∈ (S₊∙ (suc n) →∙ Y) ] fst g ∘ fst u ≡ fst f ∥₁
    onto {Y} p r e f = uncurry (Arithmetic.divide (At.G Y) d p
      (subst (Inverse p) (sym (fst (snd deg))) r) e ∣ f ∣₂)
      where
      uncurry : (Σ[ x ∈ fst (At.G Y) ] d ℤ[ At.G Y ]· x ≡ ∣ f ∣₂) →
        T.∥ Σ[ g ∈ (S₊∙ (suc n) →∙ Y) ] fst g ∘ fst u ≡ fst f ∥₁
      uncurry (x , eq) = ST.elim {B = λ y → d ℤ[ At.G Y ]· y ≡ ∣ f ∣₂ →
        T.∥ Σ[ g ∈ (S₊∙ (suc n) →∙ Y) ] fst g ∘ fst u ≡ fst f ∥₁}
        (λ _ → isProp→isSet
          (Cubical.Foundations.HLevels.isPropΠ λ _ → T.squash₁))
        (λ g a → T.map (λ b → g , cong fst b)
          (Iso.fun (ST.PathIdTrunc₀Iso {a = g ∘∙ u} {b = f}) (At.action Y g ∙ a))) x eq

private
  module Normalize {A B : Pointed₀} (h : typ A → typ (Ω B)) where
    z = h (pt A)
    f : A →∙ Ω B
    f = (λ x → sym z ∙ h x) , lCancel z
    restore : (x : typ A) → z ∙ fst f x ≡ h x
    restore x = assoc z (sym z) _ ∙ cong (_∙ h x) (rCancel z) ∙ sym (lUnit _)

abstract
  trivial : {B : Pointed₀} (n : ℕ) → Period 1 n (Ω B) →
    (h : S₊ (suc n) → typ (Ω B)) → Null h
  trivial {B} n e h = T.map (λ { (v , q) → z ∙ v , funExt λ x →
    sym (restore x) ∙ cong (z ∙_) (funExt⁻ q x) })
    (free f (sym (GroupStr.·IdR (snd (π'Gr n (Ω B))) _) ∙ e ∣ f ∣₂))
    where open Normalize {S₊∙ (suc n)} {B} h

module Pair {B : Pointed₀} (n : ℕ) {X : Type₀} (a : S₊ (suc n) → X)
    (b : S₊ (suc (suc n)) → P.cofib a) (q : collapse (b north) ≡ north)
    (m p : ℕ) (d : Degree (suc n) (collapse ∘ b , q) m) (r : Inverse p m) where
  private
    module I = Incidence (suc n) (collapse ∘ b , q) m d
    L = typ (Ω B)

    -- The meridians of the collapsed cell carry the obstruction.
    module Test (h : X → L) where
      test : S₊∙ (suc (suc n)) →∙ B
      fst test north = pt B
      fst test south = pt B
      fst test (merid u i) = h (a u) i
      snd test = refl

      contracts : (x : P.cofib a) → fst test (collapse x) ≡ pt B
      contracts (P.inl _) = refl
      contracts (P.inr x) = sym (h x)
      contracts (P.push u i) j = h (a u) (i ∧ ~ j)

      abstract
        transportLoop : {v : typ B} (s : fst test ≡ (λ _ → v)) →
          (x : S₊ (suc n)) → h (a x) ≡ h (a (ptSn (suc n)))
        transportLoop s x = subst (λ u → cong u (merid x) ≡ cong u (merid (ptSn (suc n)))) (sym s) refl

        first : Period p (suc n) B → Extend a h
        first e = attach a h (T.map (λ { (v , s) →
          h (a (ptSn (suc n))) , funExt λ x →
            transportLoop s x })
          (I.reflect p r e test T.∣ pt B , funExt (contracts ∘ b) ∣₁))

  ExtendPair : (X → L) → Type₀
  ExtendPair h = T.∥ Σ[ g ∈ (P.cofib b → L) ] ((x : X) → g (P.inr (P.inr x)) ≡ h x) ∥₁

  private
    module Correct (h : P.cofib a → L) where
      open Normalize {S₊∙ (suc (suc n))} {B} (h ∘ b)
      module With (g : S₊∙ (suc (suc n)) →∙ Ω B) (s : fst g ∘ collapse ∘ b ≡ fst f) where
        update : P.cofib a → L
        update x = h x ∙ sym (fst g (collapse x))

        abstract
          fixed : (x : X) → update (P.inr x) ≡ h (P.inr x)
          fixed x = cong (λ w → h (P.inr x) ∙ sym w)
            (cong (fst g) (sym (merid (ptSn (suc n)))) ∙ snd g) ∙ sym (rUnit _)

          constant : (x : S₊ (suc (suc n))) → update (b x) ≡ z
          constant x = cong₂ (λ u v → u ∙ sym v) (sym (restore x)) (funExt⁻ s x)
            ∙ sym (assoc z _ _) ∙ cong (z ∙_) (rCancel _) ∙ sym (rUnit z)

      abstract
        second : Period p (suc n) (Ω B) → ExtendPair (h ∘ P.inr)
        second e = T.rec T.squash₁ (λ { (g , s) →
          T.map (λ { (k , v) → k , λ x → v (P.inr x) ∙ With.fixed g s x })
            (attach b (With.update g s) T.∣ z , funExt (With.constant g s) ∣₁) })
          (I.onto p r e f)

  abstract
    first : Period p (suc n) B → (h : X → L) → Extend a h
    first e h = Test.first h e

    both : Period p (suc n) B → Period p (suc n) (Ω B) → (h : X → L) → ExtendPair h
    both e e' h = T.rec T.squash₁ (λ { (g , v) →
      T.map (λ { (k , u) → k , λ x → u x ∙ v x }) (Correct.second g e') }) (first e h)
