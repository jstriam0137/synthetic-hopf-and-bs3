{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.NullArmHeadSection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; assoc; lUnit; rCancel; symDistr)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)
import HopfInvariantOne.Geometry.PointedPushout as Push
import HopfInvariantOne.Geometry.PushoutNullArm as Split

private
  shorten : ∀ {ℓ} {X : Type ℓ} {a b c d : X} (l : a ≡ b) (w : a ≡ c) (r : c ≡ d) →
    r ∙ sym (sym l ∙ w ∙ r) ≡ sym w ∙ l
  shorten l w r = cong (r ∙_) (symDistr (sym l) (w ∙ r) ∙ cong (_∙ l) (symDistr w r))
    ∙ assoc r (sym r ∙ sym w) l ∙ cong (_∙ l) (assoc r (sym r) (sym w)
      ∙ cong (_∙ sym w) (rCancel r) ∙ sym (lUnit (sym w)))

module At {ℓ : Level} {A B D : Pointed ℓ} (f : A →∙ B) (g : A →∙ D) (null : g ≡ const∙ A D) where
  module Q = Split.Construction f g null
  C = cofib∙ (f .fst)
  P = Push.PointedPushout f g
  W = C ⋁∙ₗ D
  private
    τ = ≃∙map Q.equivalence .fst
    left : typ C → typ W
    left = inl
    right : typ D → typ W
    right = inr
    inc : typ D → typ P
    inc = inr
    w : Path (typ W) (left (pt C)) (right (pt D))
    w = push tt
    r : (a : typ A) → pt D ≡ g .fst a
    r a i = null (~ i) .fst a
  head : typ C → typ P
  head (inl tt) = inc (pt D)
  head (inr b) = inl b
  head (push a i) = (cong inc (r a) ∙ sym (push a)) i
  private
    normal : (a : typ A) → cong τ (cong inc (r a) ∙ sym (push a)) ≡ sym w ∙ cong left (push a)
    normal a = cong-∙ τ (cong inc (r a)) (sym (push a))
      ∙ cong (cong right (r a) ∙_) (cong sym (Q.forward-glue a))
      ∙ shorten (cong left (push a)) w (cong right (r a))
    face : (a : typ A) → PathP (λ i → τ (head (push a i)) ≡ left (push a i)) (sym w) refl
    face a = subst (λ k → PathP (λ i → k i ≡ left (push a i)) (sym w) refl)
      (sym (normal a)) (λ i j → compPath-filler' (sym w) (cong left (push a)) (~ j) i)
  abstract
    reads : (z : typ C) → τ (head z) ≡ left z
    reads (inl tt) = sym w
    reads (inr _) = refl
    reads (push a i) = face a i
