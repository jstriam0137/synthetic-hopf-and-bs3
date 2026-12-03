{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.IntervalFiberTriangle where

-- The actual fiber triangle for two composable arrows.  This is the
-- geometric restriction of a long tower interval to its shorter end.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (pre-fiber; post-fiber; projection; boundary)
private variable ℓ : Level

module Pullback {A B : Type ℓ} (f : A → B) (P : B → Type ℓ) where
  total : (Σ[ a ∈ A ] P (f a)) → Σ B P
  total (a , z) = f a , z
  forget : ∀ {b} {v : P b} → fiber total (b , v) → fiber f b
  forget ((a , z) , path) = a , cong fst path
  Family : (a : A) (b : B) → f a ≡ b → Type ℓ
  Family a b p = (v : P b) → fiber total (b , v)
  from : ∀ a {b} (p : f a ≡ b) (v : P b) → fiber total (b , v)
  from a p = J (Family a) (λ z → (a , z) , refl) p
  from-refl : ∀ a v → from a refl v ≡ ((a , v) , refl)
  from-refl a = funExt⁻ (JRefl (Family a) (λ z → (a , z) , refl))
  sec : ∀ a {b} (p : f a ≡ b) (v : P b) → forget (from a p v) ≡ (a , p)
  sec a p = J (λ b p → (v : P b) → forget (from a p v) ≡ (a , p))
    (λ v → cong forget (from-refl a v)) p
  ret : ∀ a (z : P (f a)) {w} (p : (f a , z) ≡ w) → from a (cong fst p) (w .snd) ≡ ((a , z) , p)
  ret a z p = J (λ w p → from a (cong fst p) (w .snd) ≡ ((a , z) , p)) (from-refl a z) p
  equivalence : ∀ {b} (v : P b) → fiber total (b , v) ≃ fiber f b
  equivalence v = isoToEquiv (iso forget (λ z → from (z .fst) (z .snd) v)
    (λ z → sec (z .fst) (z .snd) v) (λ z → ret (z .fst .fst) (z .fst .snd) (z .snd)))

module Construction {A B C : Pointed ℓ} (f : A →∙ B) (g : B →∙ C) where
  F = fiber∙ f
  Whole = fiber∙ (g ∘∙ f)
  Last = fiber∙ g
  restrict = pre-fiber g f
  include = post-fiber f g
  module P = Pullback (f .fst) (λ b → g .fst b ≡ pt C)
  equivalence : fiber∙ restrict ≃∙ F
  equivalence .fst = P.equivalence (g .snd)
  equivalence .snd = refl
  e = ≃∙map equivalence
  trace : ∀ {b b'} {z : g .fst b ≡ pt C} {w : g .fst b' ≡ pt C}
    (p : (b , z) ≡ (b' , w)) → cong (g .fst) (cong fst p) ∙ w ≡ z
  trace {b} {z = z} p = J (λ v p → cong (g .fst) (cong fst p) ∙ v .snd ≡ z) (sym (lUnit z)) p
  abstract
    projection-point : (z : typ (fiber∙ restrict))
      → include .fst (e .fst z) ≡ projection restrict .fst z
    projection-point ((a , z) , p) = ΣPathP (refl , trace p)

    inclusion-square : isHomogeneous Whole → include ∘∙ e ≡ projection restrict
    inclusion-square h = →∙Homogeneous≡ h (funExt projection-point)

    boundary-point : (p : typ (Ω Last))
      → e .fst (boundary restrict .fst p) ≡ boundary f .fst (Ω→ (projection g) .fst p)
    boundary-point p = ΣPathP (refl , cong-∙ fst (restrict .snd) p
      ∙ cong (f .snd ∙_) (rUnit (cong fst p)))

    boundary-square : isHomogeneous F → e ∘∙ boundary restrict ≡ boundary f ∘∙ Ω→ (projection g)
    boundary-square h = →∙Homogeneous≡ h (funExt boundary-point)
