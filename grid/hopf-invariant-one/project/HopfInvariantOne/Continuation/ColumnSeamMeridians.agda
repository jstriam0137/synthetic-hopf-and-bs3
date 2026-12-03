{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.ColumnSeamMeridians where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
open import Cubical.HITs.Susp.Base using (north; south; merid; Susp; suspFun)
import HopfInvariantOne.Geometry.CofiberCounit as C₀
import HopfInvariantOne.Continuation.CofiberPushoutConnectingCoordinates as Coord

module At {ℓ : Level} {A B C A′ B′ C′ : Type ℓ}
  (f : A → B) (g : A → C) (f′ : A′ → B′) (g′ : A′ → C′)
  (a : A → A′) (b : B → B′) (c : C → C′)
  (ls : (x : A) → b (f x) ≡ f′ (a x))
  (rs : (x : A) → c (g x) ≡ g′ (a x)) where
  module W = Coord.At f g f′ g′ a b c ls rs
  module M = W.M
  private
    Z = Susp W.Span
    L : cofib b → Z
    L = λ z → W.column (inl z)
    R : cofib c → Z
    R = λ z → W.column (inr z)
    left = M.left-cofiber-map .fst
    right = M.right-cofiber-map .fst
  simple-l simple-r : cofib a → Z
  simple-l = suspFun inl ∘ suspFun f ∘ C₀.connecting a
  simple-r = suspFun inr ∘ suspFun g ∘ C₀.connecting a
  trim-l : (u : cofib a) → L (left u) ≡ simple-l u
  trim-l (inl tt) = refl
  trim-l (inr _) = refl
  trim-l (push x i) k = L (compPath-filler (push (f x)) (cong inr (ls x)) (~ k) i)
  trim-r : (u : cofib a) → R (right u) ≡ simple-r u
  trim-r (inl tt) = refl
  trim-r (inr _) = refl
  trim-r (push x i) k = R (compPath-filler (push (g x)) (cong inr (rs x)) (~ k) i)
  middle : (u : cofib a) → simple-l u ≡ simple-r u
  middle (inl tt) = refl
  middle (inr _) = refl
  middle (push x i) j = merid (push x j) i
  private
    slide : (u : cofib a) (j : I) → W.column (push u j) ≡ middle u j
    slide (inl tt) j = (λ k → W.apex-glue k j) ∙ refl
    slide (inr z) j = (λ k → W.value-glue z k j) ∙ refl
    slide (push x i) j = W.mixed x i j
    left-side : (u : cofib a) → slide u i0 ≡ trim-l u
    left-side (inl tt) = sym (lUnit refl)
    left-side (inr _) = sym (lUnit refl)
    left-side (push x i) = sym (lUnit (trim-l (push x i)))
    right-side : (u : cofib a) → slide u i1 ≡ trim-r u
    right-side (inl tt) = sym (lUnit refl)
    right-side (inr _) = sym (lUnit refl)
    right-side (push x i) = sym (lUnit (trim-r (push x i)))
  abstract
    seam : (u : cofib a) → PathP (λ k → trim-l u k ≡ trim-r u k) (cong W.column (push u)) (middle u)
    seam u = subst2 (λ l r → PathP (λ k → l k ≡ r k) (cong W.column (push u)) (middle u))
      (left-side u) (right-side u) (λ k j → slide u j k)
