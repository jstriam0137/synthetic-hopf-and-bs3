{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.IteratedCoefficientSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)

lift-map : {A B : Pointed₀} (s : ℕ) → A →∙ B → Loops s A →∙ Loops s B
lift-map zero f = f
lift-map (suc s) f = lift-map s (Ω→ f)

lift-map-comp : {A B C : Pointed₀} (s : ℕ) (g : B →∙ C) (f : A →∙ B) →
  lift-map s (g ∘∙ f) ≡ lift-map s g ∘∙ lift-map s f
lift-map-comp zero g f = refl
lift-map-comp (suc s) g f = cong (lift-map s) (Ω→∘∙ g f) ∙ lift-map-comp s (Ω→ g) (Ω→ f)

raise : (A : ℕ → Pointed₀) → ((p : ℕ) → A p →∙ Ω (A (suc p))) → (p : ℕ) → A 0 →∙ Loops p (A p)
raise A up zero = idfun∙ _
raise A up (suc p) = lift-map p (up p) ∘∙ raise A up p

module Diagram (A B : ℕ → Pointed₀) (a : (p : ℕ) → A p →∙ Ω (A (suc p)))
  (b : (p : ℕ) → B p →∙ Ω (B (suc p))) (f : (p : ℕ) → A p →∙ B p)
  (one : (p : ℕ) → b p ∘∙ f p ≡ Ω→ (f (suc p)) ∘∙ a p) where
  abstract
    iterated : (p : ℕ) → raise B b p ∘∙ f 0 ≡ lift-map p (f p) ∘∙ raise A a p
    iterated zero = ∘∙-idʳ (f 0) ∙ sym (∘∙-idˡ (f 0))
    iterated (suc p) = ∘∙-assoc (lift-map p (b p)) (raise B b p) (f 0)
      ∙ cong (lift-map p (b p) ∘∙_) (iterated p)
      ∙ sym (∘∙-assoc (lift-map p (b p)) (lift-map p (f p)) (raise A a p))
      ∙ cong (_∘∙ raise A a p)
        (sym (lift-map-comp p (b p) (f p)) ∙ cong (lift-map p) (one p) ∙ lift-map-comp p (Ω→ (f (suc p))) (a p))
      ∙ ∘∙-assoc (lift-map p (Ω→ (f (suc p)))) (lift-map p (a p)) (raise A a p)
