{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinTotalAttachment where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (Σ-cong-iso-snd)
open import Cubical.Data.Sum.Base using (_⊎_) renaming (inl to real; inr to extra)
open import Cubical.Data.Sum.Properties using (⊎Iso)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push; cofib; cofib∙)
import HopfInvariantOne.Geometry.ColoredJoinAttachmentPresentation as Pres
import HopfInvariantOne.Geometry.PushoutCofiberEquivalence as Ex
import HopfInvariantOne.Geometry.CofiberCounit as C

module Family (B : Type₀) {K A D X : B → Type₀}
  (a : (b : B) → K b → A b) (e : (b : B) → K b → D b)
  (d : (b : B) → Pres.At.Data (a b) (e b) (X b)) where
  module F (b : B) = Pres.At (a b) (e b)
  ta : Σ B K → Σ B A
  ta (b , k) = b , a b k
  te : Σ B K → Σ B D
  te (b , k) = b , e b k
  module T = Pres.At ta te
  total : T.Data (Σ B X)
  T.Data.old total (b , x) = b , F.Data.old (d b) x
  T.Data.cell total (b , v) = b , F.Data.cell (d b) v
  T.Data.square total (b , k) j = b , F.Data.square (d b) k j

  flatten : Iso (Pushout ta te) (Σ[ b ∈ B ] Pushout (a b) (e b))
  Iso.fun flatten (inl (b , x)) = b , inl x
  Iso.fun flatten (inr (b , v)) = b , inr v
  Iso.fun flatten (push (b , k) i) = b , push k i
  Iso.inv flatten (b , inl x) = inl (b , x)
  Iso.inv flatten (b , inr v) = inr (b , v)
  Iso.inv flatten (b , push k i) = push (b , k) i
  Iso.ret flatten (inl _) = refl
  Iso.ret flatten (inr _) = refl
  Iso.ret flatten (push _ _) = refl
  Iso.sec flatten (b , inl _) = refl
  Iso.sec flatten (b , inr _) = refl
  Iso.sec flatten (b , push _ _) = refl

  realizes : ((b : B) → isEquiv (F.realize b (d b))) → isEquiv (T.realize total)
  realizes good = subst isEquiv (funExt same) (isoToIsEquiv combined)
    where
    combined = compIso flatten (Σ-cong-iso-snd (λ b → equivToIso (F.realize b (d b) , good b)))
    same : (x : Pushout ta te) → Iso.fun combined x ≡ T.realize total x
    same (inl _) = refl
    same (inr _) = refl
    same (push _ _) = refl

Plus : Type₀ → Type₀
Plus A = A ⊎ Unit
plus-map : {A B : Type₀} → (A → B) → Plus A → Plus B
plus-map f (real a) = real (f a)
plus-map f (extra tt) = extra tt

module Based {A K D X : Type₀} (a : K → A) (e : K → D)
  (d : Pres.At.Data a e X) where
  module F = Pres.At a e
  module T = Pres.At (plus-map a) (plus-map e)
  based : T.Data (Plus X)
  T.Data.old based = plus-map (F.Data.old d)
  T.Data.cell based = plus-map (F.Data.cell d)
  T.Data.square based (real k) = cong real (F.Data.square d k)
  T.Data.square based (extra tt) = refl

  flatten : Iso (Pushout (plus-map a) (plus-map e)) (Plus (Pushout a e))
  Iso.fun flatten (inl (real x)) = real (inl x)
  Iso.fun flatten (inl (extra tt)) = extra tt
  Iso.fun flatten (inr (real v)) = real (inr v)
  Iso.fun flatten (inr (extra tt)) = extra tt
  Iso.fun flatten (push (real k) i) = real (push k i)
  Iso.fun flatten (push (extra tt) i) = extra tt
  Iso.inv flatten (real (inl x)) = inl (real x)
  Iso.inv flatten (real (inr v)) = inr (real v)
  Iso.inv flatten (real (push k i)) = push (real k) i
  Iso.inv flatten (extra tt) = inl (extra tt)
  Iso.sec flatten (real (inl _)) = refl
  Iso.sec flatten (real (inr _)) = refl
  Iso.sec flatten (real (push _ _)) = refl
  Iso.sec flatten (extra tt) = refl
  Iso.ret flatten (inl (real x)) = refl
  Iso.ret flatten (inl (extra tt)) = refl
  Iso.ret flatten (inr (real x)) = refl
  Iso.ret flatten (inr (extra tt)) = push (extra tt)
  Iso.ret flatten (push (real k) i) = refl
  Iso.ret flatten (push (extra tt) i) j = push (extra tt) (i ∧ j)

  realizes : isEquiv (F.realize d) → isEquiv (T.realize based)
  realizes good = subst isEquiv (funExt same) (isoToIsEquiv combined)
    where
    combined = compIso flatten (⊎Iso (equivToIso (F.realize d , good)) idIso)
    same : (x : Pushout (plus-map a) (plus-map e)) → Iso.fun combined x ≡ T.realize based x
    same (inl (real x)) = refl
    same (inl (extra tt)) = refl
    same (inr (real x)) = refl
    same (inr (extra tt)) = refl
    same (push (real k) i) = refl
    same (push (extra tt) i) = refl

module Excision {A K D : Type₀} (a : K → A) (e : K → D) where
  module T = Pres.At a e
  arrow : {X : Type₀} (d : T.Data X) → cofib∙ e →∙ cofib∙ (T.Data.old d)
  arrow d = C.cofiber-map∙ e (T.Data.old d) a (T.Data.cell d) (T.Data.square d)
  equivalence : {X : Type₀} (d : T.Data X) → isEquiv (T.realize d)
    → cofib∙ e ≃∙ cofib∙ (T.Data.old d)
  equivalence d good = (arrow d .fst , T.rectify (λ X u → isEquiv (arrow u .fst))
    (Ex.Construction.left-equivalence a e .fst .snd) d good) , refl

module Extra {K D : Type₀} (e : K → D) where
  collapse : Iso (cofib (plus-map e)) (cofib e)
  Iso.fun collapse (inl tt) = inl tt
  Iso.fun collapse (inr (real d)) = inr d
  Iso.fun collapse (inr (extra tt)) = inl tt
  Iso.fun collapse (push (real k) i) = push k i
  Iso.fun collapse (push (extra tt) i) = inl tt
  Iso.inv collapse (inl tt) = inl tt
  Iso.inv collapse (inr d) = inr (real d)
  Iso.inv collapse (push k i) = push (real k) i
  Iso.sec collapse (inl tt) = refl
  Iso.sec collapse (inr d) = refl
  Iso.sec collapse (push k i) = refl
  Iso.ret collapse (inl tt) = refl
  Iso.ret collapse (inr (real d)) = refl
  Iso.ret collapse (inr (extra tt)) = push (extra tt)
  Iso.ret collapse (push (real k) i) = refl
  Iso.ret collapse (push (extra tt) i) j = push (extra tt) (i ∧ j)
  remove : cofib∙ (plus-map e) ≃∙ cofib∙ e
  remove = isoToEquiv collapse , refl
