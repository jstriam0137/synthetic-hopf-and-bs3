{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IteratedReading where

-- Adjunction for an iterated suspension, retaining the group law
-- from the first loop and naturality in the target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.HITs.Susp using (Susp∙; toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→const; Ω→∘; Ω^_; Ω^→)
open import StemSeven.LoopProducts using (product)

tower : ℕ → Pointed₀ → Pointed₀
tower zero A = A
tower (suc n) A = tower n (Susp∙ (typ A))

read : {A B : Pointed₀} (n : ℕ) → (tower n A →∙ Ω B) → (A →∙ Ω ((Ω^ n) B))
read zero f = f
read {A} (suc n) f = Ω→ (read {A = Susp∙ (typ A)} n f) ∘∙ toSuspPointed A

abstract
  add : (n : ℕ) {A B : Pointed₀} (f g h : tower n A →∙ Ω B)
    → ((x : typ (tower n A)) → fst h x ≡ fst f x ∙ fst g x)
    → (x : typ A) → fst (read {A} n h) x ≡ fst (read {A} n f) x ∙ fst (read {A} n g) x
  add zero f g h p = p
  add (suc n) {A} {B} f g h p x =
    product (r f) (r g) (r h) (add n {D} f g h p) (fst (toSuspPointed A) x)
    where
    D : Pointed₀
    D = Susp∙ (typ A)
    r : (tower n D →∙ Ω B) → (D →∙ Ω ((Ω^ n) B))
    r = read {D} {B} n

  read-zero : (n : ℕ) {A B : Pointed₀} →
    read {A} {B} n (const∙ _ _) ≡ const∙ _ _
  read-zero zero = refl
  read-zero (suc n) {A} {B} = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
    cong (λ g → fst g (fst (toSuspPointed A) x))
      (cong Ω→ (read-zero n {Susp∙ (typ A)} {B}) ∙ Ω→const))

  natural : (n : ℕ) {A B C : Pointed₀} (g : B →∙ C) (f : tower n A →∙ Ω B)
    → read {A} n (Ω→ g ∘∙ f) ≡ (Ω→ (Ω^→ n g) ∘∙ read {A} n f)
  natural zero g f = refl
  natural (suc n) {A} g f =
    →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
      cong (λ h → fst (Ω→ h) (fst (toSuspPointed A) x)) (natural n {D} g f)
      ∙ Ω→∘ (Ω→ (Ω^→ n g)) (read {D} n f) (fst (toSuspPointed A) x))
    where
    D : Pointed₀
    D = Susp∙ (typ A)
