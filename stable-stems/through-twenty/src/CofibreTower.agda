{-# OPTIONS --safe --cubical --guardedness #-}
module CofibreTower where

-- For A → B → C, the quotient of C/A by B/A is C/B.
-- Both maps are explicit, including the square on the collapsed A.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
import FibreConeExcision
open import Cubical.HITs.Pushout using (cofib; inl; inr; push)

module Along {A B C : Type₀} (f : A → B) (g : B → C) where
  map : cofib f → cofib (g ∘ f)
  map (inl tt) = inl tt
  map (inr y) = inr (g y)
  map (push x i) = push x i

  forget : cofib map → cofib g
  forget (inl tt) = inl tt
  forget (inr (inl tt)) = inl tt
  forget (inr (inr z)) = inr z
  forget (inr (push x i)) = push (f x) i
  forget (push (inl tt) j) = inl tt
  forget (push (inr y) j) = push y j
  forget (push (push x i) j) = push (f x) (i ∧ j)

  raise : cofib g → cofib map
  raise (inl tt) = inl tt
  raise (inr z) = inr (inr z)
  raise (push y i) = push (inr y) i

  private
    square : A → I → I → I → cofib map
    square x i j t = hcomp (λ k → λ
      { (i = i0) → push (push x (~ t ∧ ~ k)) (t ∧ j)
      ; (i = i1) → push (inr (f x)) j
      ; (t = i0) → push (inr (f x)) (i ∧ j)
      ; (t = i1) → push (push x i) j
      ; (j = i0) → inl tt })
      (push (push x (i ∨ ~ t)) ((i ∨ t) ∧ j))

    result : Iso (cofib map) (cofib g)
    Iso.fun result = forget
    Iso.inv result = raise
    Iso.sec result (inl tt) = refl
    Iso.sec result (inr z) = refl
    Iso.sec result (push y i) = refl
    Iso.ret result (inl tt) = refl
    Iso.ret result (inr (inl tt)) = push (inl tt)
    Iso.ret result (inr (inr z)) = refl
    Iso.ret result (inr (push x i)) t = square x i i1 t
    Iso.ret result (push (inl tt) j) t = push (inl tt) (t ∧ j)
    Iso.ret result (push (inr y) j) = refl
    Iso.ret result (push (push x i) j) t = square x i j t

  quotient : cofib map ≃ cofib g
  quotient = isoToEquiv result

  module Estimate (n a b : ℕ) (range : a + b ≡ suc n + 1)
    (u : isConnected (suc a) (cofib f)) (v : isConnectedFun (suc b) map) where
    X : Pointed₀
    X = cofib f , inl tt
    Y : Pointed₀
    Y = cofib (g ∘ f) , inl tt
    h : X →∙ Y
    h = map , refl
    private module D = FibreConeExcision.Attachment n a b range u h v
    Z : Pointed₀
    Z = cofib g , inl tt
    H = π'Gr n Y

    abstract
      bound : (m k : ℕ) → Exponent m (π'Gr n X) → Exponent k (π'Gr n Z) → Exponent (m · k) H
      bound m k low high x = T.rec (S.squash₂ _ _) (λ { (v , t) →
        multiply H x m k ∙ cong (pos m ℤ[ H ]·_) (sym t)
        ∙ sym (homPresℤ· i v (pos m)) ∙ cong (fst i) (low v) ∙ IsGroupHom.pres1 (snd i) })
        (D.kernel _ (homPresℤ· j x (pos k) ∙ target (fst j x)))
        where
        i : GroupHom (π'Gr n X) H
        i = π'∘∙Hom n h
        j : GroupHom H (π'Gr n D.Y)
        j = π'∘∙Hom n D.j
        target : Exponent k (π'Gr n D.Y)
        target = subst (λ W → Exponent k (π'Gr n W))
          (sym (ua∙ {A = D.Y} {B = Z} quotient refl)) high

abstract
  move : (n k : ℕ) (X Y : Pointed₀) → T.∥ typ X ≃ typ Y ∥₁ →
    isConnected 2 (typ Y) → Exponent k (π'Gr n Y) → Exponent k (π'Gr n X)
  move n k X Y e c h = T.rec prop (λ r → Tr.rec prop
    (λ p → subst (λ W → Exponent k (π'Gr n W)) (sym (ua∙ {A = X} {B = Y} r p)) h)
    (fst (isConnectedPath 1 c (fst r (pt X)) (pt Y)))) e
    where
    prop : isProp (Exponent k (π'Gr n X))
    prop = isPropΠ λ _ → S.squash₂ _ _
