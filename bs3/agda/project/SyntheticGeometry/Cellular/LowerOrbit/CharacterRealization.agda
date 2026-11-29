{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.LowerOrbit.CharacterRealization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupIso; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupHom; invGroupIso; GroupIso→GroupHom; makeIsGroupHom)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πGr; πFun; πHom)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import SyntheticGeometry.Cellular.LowerOrbit.RealizeLoopTransfer as T
import SyntheticGeometry.Cellular.LowerOrbit.CharacterComparison as C

private
  variable
    ℓX ℓY : Level

raw-iso : (Y : Pointed ℓY) (groupoid : isGroupoid (typ Y))
  → GroupIso (T.loop-group Y groupoid) (πGr 0 Y)
raw-iso Y groupoid = invIso (ST.setTruncIdempotentIso (groupoid (pt Y) (pt Y)))
  , makeIsGroupHom (λ p q → refl)

-- This is the literal truncation loop map, with a set-truncation
-- source. Its inverse is the canonical path encoder of Truncation.
truncation-loop-iso : (X : Pointed ℓX)
  → GroupIso (πGr 0 X)
      (T.loop-group (Tr.hLevelTrunc∙ 3 X) (Tr.isOfHLevelTrunc 3))
truncation-loop-iso X =
  compIso Tr.setTruncTrunc2Iso (invIso (Tr.PathIdTruncIso 2))
  , makeIsGroupHom
    (ST.elim2 (λ p q → isProp→isSet (Tr.isOfHLevelTrunc 3 _ _ _ _))
      (λ p q → cong-∙ Tr.∣_∣ p q))

module Realization (X : Pointed ℓX) (Y : Pointed ℓY)
  (connected : isConnected 2 (typ X)) (groupoid : isGroupoid (typ Y))
  (h : GroupHom (πGr 0 X) (πGr 0 Y)) where

  X' : Pointed ℓX
  X' = Tr.hLevelTrunc∙ 3 X

  connected' : isConnected 2 (typ X')
  connected' = isOfHLevelRetractFromIso 0
    (invIso (Tr.truncOfTruncIso 2 1)) connected

  raw-character : GroupHom (T.loop-group X' (Tr.isOfHLevelTrunc 3))
    (T.loop-group Y groupoid)
  raw-character = compGroupHom
    (GroupIso→GroupHom (invGroupIso (truncation-loop-iso X)))
    (compGroupHom h (GroupIso→GroupHom (invGroupIso (raw-iso Y groupoid))))

  module Transfer = T.Transfer X' Y connected' (Tr.isOfHLevelTrunc 3) groupoid
    (fst raw-character) (IsGroupHom.pres· (snd raw-character))

  pointed : X →∙ Y
  pointed = (λ x → Transfer.realized Tr.∣ x ∣) , Transfer.at-point

  on-character : (g : fst (πGr 0 X)) → πFun 0 pointed g ≡ fst h g
  on-character = ST.elim (λ g → isProp→isSet (ST.squash₂ _ _))
    (λ p → cong ST.∣_∣₂ (Transfer.on-loops (cong Tr.∣_∣ p))
      ∙ Iso.sec (fst (raw-iso Y groupoid)) _
      ∙ cong (fst h) (Iso.ret (fst (truncation-loop-iso X)) ST.∣ p ∣₂))

abstract
  realize : (X : Pointed ℓX) (Y : Pointed ℓY)
    → isConnected 2 (typ X) → isGroupoid (typ Y)
    → (h : GroupHom (πGr 0 X) (πGr 0 Y))
    → Σ[ f ∈ (X →∙ Y) ] ((g : fst (πGr 0 X)) → πFun 0 f g ≡ fst h g)
  realize X Y connected groupoid h =
    Realization.pointed X Y connected groupoid h ,
    Realization.on-character X Y connected groupoid h

private
  unbase : {Y : Type ℓY} {a b y : Y} (pa : a ≡ y) (pb : b ≡ y)
    (p : a ≡ a) (q : b ≡ b)
    → (sym pa ∙∙ p ∙∙ pa) ≡ (sym pb ∙∙ q ∙∙ pb)
    → p ∙ (pa ∙ sym pb) ≡ (pa ∙ sym pb) ∙ q
  unbase {ℓY = ℓY} {Y = Y} {a = a} {b = b} {y = y} pa pb = main a (sym pa) b (sym pb)
    where
    statement : (a : Y) → y ≡ a → (b : Y) → y ≡ b → Type ℓY
    statement a pa b pb = (p : a ≡ a) (q : b ≡ b)
      → (pa ∙∙ p ∙∙ sym pa) ≡ (pb ∙∙ q ∙∙ sym pb)
      → p ∙ (sym pa ∙ pb) ≡ (sym pa ∙ pb) ∙ q
    at-base : statement y refl y refl
    at-base p q equation =
      cong (p ∙_) (sym (rUnit refl)) ∙ equation
      ∙ sym (rUnit q) ∙ lUnit q ∙ cong (_∙ q) (rUnit refl)
    main : (a : Y) (pa : y ≡ a) (b : Y) (pb : y ≡ b) → statement a pa b pb
    main a pa = J (λ a pa → (b : Y) (pb : y ≡ b) → statement a pa b pb)
      (λ b pb → J (statement y refl) at-base pb) pa

abstract
  equal-maps : {X : Pointed ℓX} {Y : Pointed ℓY}
    → isConnected 2 (typ X) → isGroupoid (typ Y)
    → (f g : X →∙ Y)
    → ((p : fst (πGr 0 X)) → πFun 0 f p ≡ πFun 0 g p)
    → (x : typ X) → fst f x ≡ fst g x
  equal-maps {X = X} {Y = Y} connected groupoid f g equal =
    C.Detection.detect (pt X) connected groupoid (fst f) (fst g)
      (snd f ∙ sym (snd g)) (λ p →
        unbase (snd f) (snd g) (cong (fst f) p) (cong (fst g) p)
          (cong (Iso.inv (fst (raw-iso Y groupoid))) (equal ST.∣ p ∣₂)))
