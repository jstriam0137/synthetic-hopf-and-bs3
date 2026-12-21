{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ConeRecovery where

-- Every pointed map out of a cofiber comes from a pointed null.
-- Recover the path itself, so that later Toda constructions can
-- use it as an input. No connectedness assumption is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Data.Unit using (tt)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)

module For {A B : Pointed₀} (g : A →∙ B) where
  module C = PointedArrow g

  private
    module Strict {Y : Type₀} (v : typ C.Cofiber → Y) where
      D : Pointed₀
      D = Y , v (inl tt)
      p : (x : typ A) → v (inr (fst g x)) ≡ pt D
      p x = sym (cong v (push x))
      s : v (inr (fst g (pt A))) ≡ v (inr (pt B))
      s = cong (λ z → v (inr z)) (snd g)
      b : B →∙ D
      b = (λ z → v (inr z)) , (sym s ∙ p (pt A))

      null : b ∘∙ g ≡ const∙ _ _
      null = ΣPathP (funExt p , ((assoc s (sym s) (p (pt A))
        ∙ cong (_∙ p (pt A)) (rCancel s) ∙ sym (lUnit _))
        ◁ λ i j → p (pt A) (i ∨ j)))

      read : C.specified-extension b null ≡ (v , refl)
      read = ΣPathP (funExt eq , refl)
        where
        eq : (x : typ C.Cofiber) → fst (C.specified-extension b null) x ≡ v x
        eq (inl tt) = refl
        eq (inr y) = refl
        eq (push x i) = refl

  Presentation : {D : Pointed₀} (v : C.Cofiber →∙ D) → Type₀
  Presentation {D} v = Σ[ u ∈ (B →∙ D) ] Σ[ r ∈ (u ∘∙ g ≡ const∙ _ _) ]
    C.specified-extension u r ≡ v

  abstract
    present : {D : Pointed₀} (v : C.Cofiber →∙ D) → Presentation v
    present {D} = →∙J {A = C.Cofiber} {B = typ D} (λ z v → Presentation {typ D , z} v)
      (λ v → Strict.b v , Strict.null v , Strict.read v)

    recover : {D : Pointed₀} (v : C.Cofiber →∙ D) (u : B →∙ D) →
      v ∘∙ C.quotient ≡ u → Σ[ r ∈ (u ∘∙ g ≡ const∙ _ _) ] C.specified-extension u r ≡ v
    recover v u t = let b , p , q = present v
      in subst (λ w → Σ[ r ∈ (w ∘∙ g ≡ const∙ _ _) ] C.specified-extension w r ≡ v)
        (sym (C.specified-extension-codomain b p) ∙ cong (_∘∙ C.quotient) q ∙ t) (p , q)

    killed : {D : Pointed₀} (v : C.Cofiber →∙ D) → (v ∘∙ C.quotient) ∘∙ g ≡ const∙ _ _
    killed v = fst (recover v _ refl)
