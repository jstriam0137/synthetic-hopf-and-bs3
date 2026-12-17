{-# OPTIONS --safe --cubical --guardedness #-}
module SingleAction where

-- Adjoining a passive join factor to an action joins its Hopf
-- construction with the identity. All changes of coordinates are
-- equivalences, without a choice of sphere orientations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun; _∘_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv;
  isEquiv; invEq; retEq; secEq; rCancelIsEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; invSuspIso;
  Susp-iso-joinBool; congSuspEquiv)
open import Cubical.HITs.Join as J using (join; inl; inr; push; join→; joinAssocDirect)
import SyntheticGeometry.BS3.Polar.JoinMaps as JM
open import HopfAction using (hopf)

private
  swap : {A B : Type₀} → join A B ≃ join B A
  swap = isoToEquiv J.join-comm

  -- A suspension chart in which all of A collapses to the south
  -- pole and only the edges from false traverse the meridians.
  collapse : (A : Type₀) → join Bool A ≃ Susp A
  collapse A = compEquiv swap (compEquiv (isoToEquiv (invIso Susp-iso-joinBool))
    (isoToEquiv invSuspIso))

  -- The filling cube of the direct join associator.
  face : {A B C : Type₀} (a : A) (b : B) (c : C) →
    I → I → I → join A (join B C)
  face a b c i j = hfill
    (λ k → λ { (i = i0) → push a (inr c) (j ∧ k)
             ; (i = i1) → inr (push b c j)
             ; (j = i0) → push a (inl b) i
             ; (j = i1) → push a (inr c) (i ∨ k) })
    (inS (push a (push b c j) i))

  module Shift (Y L : Type₀) where
    cell : Y → L → I → I → I → Susp (join Y L)
    cell y l i j = hfill
      (λ k → λ { (i = i0) → merid (inr l) (j ∧ k)
               ; (i = i1) → south
               ; (j = i0) → merid (inl y) i
               ; (j = i1) → merid (inr l) (i ∨ k) })
      (inS (merid (push y l j) i))

    map : join (Susp Y) L → Susp (join Y L)
    map (inl north) = north
    map (inl south) = south
    map (inl (merid y i)) = merid (inl y) i
    map (inr l) = south
    map (push north l j) = merid (inr l) j
    map (push south l j) = south
    map (push (merid y i) l j) = cell y l i j i1

    source = JM.map-equiv (collapse Y) (idEquiv L)
    target = compEquiv joinAssocDirect (collapse (join Y L))

    compare : (z : join (join Bool Y) L) → map (fst source z) ≡ fst target z
    compare (inl (inl false)) = refl
    compare (inl (inl true)) = refl
    compare (inl (inr y)) = refl
    compare (inl (push false y i)) = refl
    compare (inl (push true y i)) = refl
    compare (inr l) = refl
    compare (push (inl false) l j) = refl
    compare (push (inl true) l j) = refl
    compare (push (inr y) l j) = refl
    compare (push (push false y i) l j) s = hcomp
      (λ k → λ { (i = i0) → merid (inr l) (j ∧ k)
               ; (i = i1) → south
               ; (j = i0) → merid (inl y) i
               ; (j = i1) → merid (inr l) (i ∨ k)
               ; (s = i0) → cell y l i j k
               ; (s = i1) → fst (collapse (join Y L)) (face false y l i j k) })
      (merid (push y l j) i)
    compare (push (push true y i) l j) s = hcomp
      (λ k → λ { (i = i0) → south ; (i = i1) → south
               ; (j = i0) → south ; (j = i1) → south
               ; (s = i0) → south
               ; (s = i1) → fst (collapse (join Y L)) (face true y l i j k) })
      south

    equiv : join (Susp Y) L ≃ Susp (join Y L)
    equiv = map , rCancelIsEquiv map (fst source)
      (subst isEquiv (sym (funExt compare)) (snd target)) (snd source)

  module Extend {T X Y : Type₀} (L : Type₀) (P : T → X → Y) where
    open Shift Y L using (map; cell)
    action : T → join X L → join Y L
    action t = join→ (P t) (idfun L)

    abstract
      square : (z : join (join T X) L) →
        map (join→ (hopf P) (idfun L) z) ≡ hopf action (fst joinAssocDirect z)
      square (inl (inl t)) = refl
      square (inl (inr x)) = refl
      square (inl (push t x i)) = refl
      square (inr l) = refl
      square (push (inl t) l j) = refl
      square (push (inr x) l j) = refl
      square (push (push t x i) l j) s = hcomp
        (λ k → λ { (i = i0) → merid (inr l) (j ∧ k)
                 ; (i = i1) → south
                 ; (j = i0) → merid (inl (P t x)) i
                 ; (j = i1) → merid (inr l) (i ∨ k)
                 ; (s = i0) → cell (P t x) l i j k
                 ; (s = i1) → hopf action (face t x l i j k) })
        (merid (push (P t x) l j) i)

  turn : {X Y L : Type₀} (f : X → Y) (z : join L X) →
    fst swap (join→ (idfun L) f z) ≡ join→ f (idfun L) (fst swap z)
  turn f (inl l) = refl
  turn f (inr x) = refl
  turn f (push l x i) = refl

  turn-back : {X Y L : Type₀} (f : X → Y) (z : join X L) →
    fst swap (join→ f (idfun L) z) ≡ join→ (idfun L) f (fst swap z)
  turn-back f (inl x) = refl
  turn-back f (inr l) = refl
  turn-back f (push x l i) = refl

module Add {T X Y : Type₀} (L : Type₀) (P : T → X → Y) where
  private
    module E = Extend L P
    sh = Shift.equiv Y L
    start = JM.map-equiv (idEquiv T) (swap {X} {L})
    mid = compEquiv joinAssocDirect start

  action : T → join L X → join L Y
  action t = join→ (idfun L) (P t)

  source : join T (join L X) ≃ join L (join T X)
  source = compEquiv (invEquiv mid) swap

  target : Susp (join L Y) ≃ join L (Susp Y)
  target = compEquiv (congSuspEquiv swap) (compEquiv (invEquiv sh) swap)

  private
    step : (z : join T (join X L)) →
      suspFun (fst swap) (hopf action (fst start z)) ≡ hopf E.action z
    step (inl t) = refl
    step (inr x) = refl
    step (push t x i) j = merid
      ((turn (P t) (fst swap x) ∙ cong (E.action t) (J.join-commFun² x)) j) i

  abstract
    square : (z : join T (join L X)) →
      fst target (hopf action z) ≡ join→ (idfun L) (hopf P) (fst source z)
    square z = cong (fst target ∘ hopf action) (sym (secEq mid z))
      ∙ cong (fst swap) (cong (invEq sh)
        (step (fst joinAssocDirect x) ∙ sym (E.square x))
        ∙ retEq sh (join→ (hopf P) (idfun L) x))
      ∙ turn-back (hopf P) x
      where
      x : join (join T X) L
      x = invEq mid z
