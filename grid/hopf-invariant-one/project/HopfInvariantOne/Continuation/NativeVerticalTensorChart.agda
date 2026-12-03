{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.NativeVerticalTensorChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; assoc; cong-∙)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as Cogap
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Serre.MixedFiberCores as Core

module At {ℓ : Level} (X Y : Pointed ℓ) {B : Type ℓ} (g : typ Y → B) where
  private module V = Core.Vertical X Y g
  arrow : Y →∙ V.B∙
  arrow = g , refl
  module G where
    open PointedArrow arrow public using (Cofiber; quotient)
    open Cogap.Cogap arrow public using (relative-loop; relative-loop-value)
  module C where
    open PointedArrow V.v public using (Cofiber; quotient)
    open Cogap.Cogap V.v public using (relative-loop; relative-loop-value)

  slice : typ X → G.Cofiber →∙ C.Cofiber
  slice x .fst (inl tt) = inl tt
  slice x .fst (inr b) = inr (inr (x , b))
  slice x .fst (push y i) = push (inr (x , y)) i
  slice x .snd = refl

  private
    axis : I → G.Cofiber →∙ C.Cofiber
    axis k .fst (inl tt) = inl tt
    axis k .fst (inr b) = inr (push (inr b) (~ k))
    axis k .fst (push y i) = push (push (inr y) (~ k)) i
    axis k .snd = refl
    apex : axis i1 ≡ const∙ G.Cofiber C.Cofiber
    apex k .fst (inl tt) = inl tt
    apex k .fst (inr b) = push (pt (X ⋀∙ Y)) (~ k)
    apex k .fst (push y i) = push (pt (X ⋀∙ Y)) (i ∧ ~ k)
    apex k .snd = refl

  slices : X →∙ (G.Cofiber →∙ C.Cofiber ∙)
  slices = slice , ΣPathP (funExt (λ { (inl tt) → refl ; (inr _) → refl ; (push _ _) → refl }) , refl)
    ∙ (λ i → axis i) ∙ apex

  into : X ⋀∙ G.Cofiber →∙ C.Cofiber
  into = Smash.uncurry slices

  private
    fbase = pt (X ⋀∙ Y)
    cp : (a : typ (X ⋀∙ Y)) → inl tt ≡ C.quotient .fst (V.v .fst a)
    cp = push
    gp : (y : typ Y) → inl tt ≡ G.quotient .fst (g y)
    gp = push
    axisL : (x : typ X) → pt (X ⋀∙ V.B∙) ≡ inr (x , pt V.B∙)
    axisL x = push (inl x)
    leftAxis : (x : typ X) → fbase ≡ inr (x , pt Y)
    leftAxis x = push (inl x)
    vertex : (x : typ X) → B → typ (X ⋀∙ V.B∙)
    vertex x b = inr (x , b)
    cone : (x : typ X) → sym (cp (inr (x , pt Y))) ≡
      cong (C.quotient .fst) (sym (axisL x)) ∙ sym (cp fbase)
    cone x = J (λ (z : typ (X ⋀∙ Y)) e → sym (cp z) ≡ cong (λ s → C.quotient .fst (V.v .fst s)) (sym e) ∙ sym (cp fbase))
      (lUnit (sym (cp fbase))) (leftAxis x)

  abstract
    loop : (x : typ X) (w : typ V.G) →
      Ω→ (slice x) .fst (G.relative-loop .fst w) ≡ C.relative-loop .fst (V.core .fst (inr (x , w)))
    loop x (y , p) =
      sym (rUnit (cong (slice x .fst) (G.relative-loop .fst (y , p))))
      ∙ cong-∙ (slice x .fst) (gp y) (cong (G.quotient .fst) p ∙ G.quotient .snd)
      ∙ cong (cp (inr (x , y)) ∙_) (
        cong-∙ (slice x .fst) (cong (G.quotient .fst) p) (G.quotient .snd)
        ∙ cong (cong (λ b → C.quotient .fst (vertex x b)) p ∙_) (cong (cong (slice x .fst)) (sym (lUnit (sym (gp (pt Y))))) ∙ cone x)
        ∙ assoc (cong (λ b → C.quotient .fst (vertex x b)) p) (cong (C.quotient .fst) (sym (axisL x))) (sym (cp fbase))
        ∙ cong₂ _∙_ (sym (cong-∙ (C.quotient .fst) (cong (vertex x) p) (sym (axisL x)))
            ∙ cong (cong (C.quotient .fst)) (sym (V.trace x (y , p))))
            (lUnit (sym (cp fbase))))
