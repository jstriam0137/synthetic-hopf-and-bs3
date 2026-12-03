{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.SplitHeadMeridian where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath; compPathr-cancel)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib∙; push; inl; inr)
open import Cubical.HITs.Susp.Base using (north; Susp; suspFun)
import HopfInvariantOne.Geometry.CofiberCounit as C₀
import HopfInvariantOne.Continuation.SplitHeadConnecting as Head
import HopfInvariantOne.Continuation.FactorNullSuspension as Factor
import HopfInvariantOne.Continuation.SplitRightNullSuspension as Null
import HopfInvariantOne.Continuation.ColumnSeamMeridians as Seam

private
  agree : ∀ {ℓ} (P : I → Type ℓ) {v w : P i0} {z z′ : P i1} (s : PathP P v z) (t : PathP P w z′) → z ≡ z′ → v ≡ w
  agree P s t p = (λ i → transp (λ j → P (i ∧ ~ j)) (~ i) (s i))
    ∙ cong (transport (λ j → P (~ j))) p ∙ sym (λ i → transp (λ j → P (i ∧ ~ j)) (~ i) (t i))

module At {ℓ : Level} {A B C A′ B′ C′ : Pointed ℓ}
  (f : A →∙ B) (f′ : A′ →∙ B′) (g′ : A′ →∙ C′)
  (a : A →∙ A′) (b : B →∙ B′) (c : C →∙ C′) (t : A′ →∙ C)
  (ls : b ∘∙ f ≡ f′ ∘∙ a) (fac : c ∘∙ t ≡ g′) where
  module P = Head.At f f′ g′ a b c t ls fac
  module Q = P.Q
  module W = P.W
  module H = P.H
  private module F = Factor.At (a .fst) (c .fst) (t .fst)
  private module N = Null.At f f′ g′ a b c t ls fac
  module S = Seam.At (f .fst) ((t ∘∙ a) .fst) (f′ .fst) (g′ .fst)
    (a .fst) (b .fst) (c .fst) (λ x i → ls i .fst x) (λ x i → Q.right-square i .fst x)
  private
    U = cofib∙ (a .fst)
    V = cofib∙ (c .fst)
    Z = Susp W.Span
    rr : typ U → typ V
    rr = Q.M.R.right-cofiber-map .fst
    inc : typ V → typ H.P
    inc = inr
    R : typ V → Z
    R z = W.column (inr z)
    up : Susp (typ C) → Z
    up = suspFun inr
    δ = C₀.connecting (c .fst)
    h : (z : typ V) → R z ≡ up (δ z)
    h (inl tt) = refl
    h (inr _) = refl
    h (push _ _) = refl
    null : (u : typ U) → rr u ≡ inl tt
    null u i = Q.right-null i .fst u
    cone : (u : typ U) → S.simple-r u ≡ north
    cone u = cong up (F.cone u)
    march : (u : typ U) → PathP (λ i → h (rr u) i ≡ S.simple-r u) (S.trim-r u) (cong up (N.target-trim u))
    march (inl tt) = refl
    march (inr _) = refl
    march (push x i) k j = h (compPath-filler (push (t .fst (a .fst x))) (λ r → inr (Q.right-square r .fst x)) (~ j) i) k
    normalize : (u : typ U) → cong R (null u) ≡ S.trim-r u ∙ cone u
    normalize u = agree (λ i → h (rr u) i ≡ north)
      (λ k j → h (null u j) k) (λ k → march u k ∙ cone u)
      (cong (cong up) (N.computes u) ∙ cong-∙ up (N.target-trim u) (F.cone u))
  -- The entire mixed corner remains a varying meridian of the original pushout.
  upper : (u : typ U) → Path Z north (S.simple-l u)
  upper u = sym (cone u) ∙ sym (S.middle u)
  read : typ H.C → Z
  read z = W.column (H.head z)
  cap : (u : typ U) → cong read (push u) ≡ upper u ∙ sym (S.trim-l u)
  cap u = step ∙ sym (compPathr-cancel (sym l) p) ∙ cong (_∙ sym l)
    (sym (Square→compPath (λ i j → slide i j)) ∙ sym (lUnit (upper u)))
    where
    l = S.trim-l u
    r = S.trim-r u
    seam = cong W.column (push u)
    p = sym (r ∙ cone u) ∙ sym seam
    step : cong read (push u) ≡ p
    step = cong-∙ W.column (cong inc (sym (null u))) (sym (push u))
      ∙ cong (_∙ sym seam) (cong sym (normalize u))
    slide : PathP (λ i → north ≡ l i) p (upper u)
    slide i = sym (compPath-filler' r (cone u) (~ i)) ∙ sym (S.seam u i)
