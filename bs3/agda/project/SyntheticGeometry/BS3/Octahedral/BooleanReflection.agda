{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.BooleanReflection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; Bool≡; _and_; _or_; not; false≢true)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck

private
  variable
    ℓ ℓ' ℓ'' : Level

bool-eqb : Bool → Bool → Bool
bool-eqb = Bool≡

bool-eqb-sound : (b c : Bool) → bool-eqb b c ≡ true → b ≡ c
bool-eqb-sound true true _ = refl
bool-eqb-sound true false p = Empty.rec (false≢true p)
bool-eqb-sound false true p = Empty.rec (false≢true p)
bool-eqb-sound false false _ = refl

implies : Bool → Bool → Bool
implies b c = not b or c

implies-sound : (b c : Bool) → implies b c ≡ true → b ≡ true → c ≡ true
implies-sound false c h p = Empty.rec (false≢true p)
implies-sound true c h p = h

record Exhaustion (A : Type ℓ) : Type ℓ where
  field
    all : (A → Bool) → Bool
    sound : (p : A → Bool) → all p ≡ true → (x : A) → p x ≡ true
open Exhaustion public

fin-exhaustion : (n : ℕ) → Exhaustion (Fin n)
fin-exhaustion n .all = all-fin n
fin-exhaustion n .sound = all-fin-sound n

bool-exhaustion : Exhaustion Bool
bool-exhaustion .all p = p true and p false
bool-exhaustion .sound p h true = fst (both-true (p true) (p false) h)
bool-exhaustion .sound p h false = snd (both-true (p true) (p false) h)

product-exhaustion : {A : Type ℓ} {B : Type ℓ'}
  → Exhaustion A → Exhaustion B → Exhaustion (A × B)
product-exhaustion e d .all p = e .all (λ x → d .all (λ y → p (x , y)))
product-exhaustion e d .sound p h (x , y) =
  d .sound (λ y → p (x , y)) (e .sound (λ x → d .all (λ y → p (x , y))) h x) y

triple-exhaustion : (a b c : ℕ) → Exhaustion (Triple a b c)
triple-exhaustion a b c =
  product-exhaustion (fin-exhaustion a)
    (product-exhaustion (fin-exhaustion b) (fin-exhaustion c))

check-equality : {A : Type ℓ} {B : Type ℓ'} (e : Exhaustion A)
  (eq : B → B → Bool) (eq-sound : (x y : B) → eq x y ≡ true → x ≡ y)
  (f g : A → B) → e .all (λ x → eq (f x) (g x)) ≡ true
  → (x : A) → f x ≡ g x
check-equality e eq eq-sound f g p x = eq-sound (f x) (g x)
  (e .sound (λ x → eq (f x) (g x)) p x)
