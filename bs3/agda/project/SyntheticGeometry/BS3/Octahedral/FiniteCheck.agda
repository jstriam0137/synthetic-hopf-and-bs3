{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.FiniteCheck where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; true; false; _and_; false≢true)
open import Cubical.Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
open import Cubical.Data.Fin.Recursive public using (Fin; toℕ; isSetFin)
  renaming (zero to fzero; suc to fsuc)
import Cubical.Data.Fin as Ordinal
open import Cubical.Data.Nat.Order.Inductive using (isProp<ᵗ)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty

both-true : (b c : Bool) → (b and c) ≡ true → (b ≡ true) × (c ≡ true)
both-true false c h = Empty.rec (false≢true h)
both-true true false h = Empty.rec (false≢true h)
both-true true true h = refl , refl

all-fin : (n : ℕ) → (Fin n → Bool) → Bool
all-fin zero p = true
all-fin (suc n) p = p fzero and all-fin n (p ∘ fsuc)

all-fin-sound : (n : ℕ) (p : Fin n → Bool)
  → all-fin n p ≡ true → (x : Fin n) → p x ≡ true
all-fin-sound zero p h ()
all-fin-sound (suc n) p h fzero = fst (both-true _ _ h)
all-fin-sound (suc n) p h (fsuc x) =
  all-fin-sound n (p ∘ fsuc) (snd (both-true _ _ h)) x

eq-fin : (n : ℕ) → Fin n → Fin n → Bool
eq-fin zero ()
eq-fin (suc n) fzero fzero = true
eq-fin (suc n) fzero (fsuc y) = false
eq-fin (suc n) (fsuc x) fzero = false
eq-fin (suc n) (fsuc x) (fsuc y) = eq-fin n x y

eq-fin-sound : (n : ℕ) (x y : Fin n) → eq-fin n x y ≡ true → x ≡ y
eq-fin-sound zero ()
eq-fin-sound (suc n) fzero fzero h = refl
eq-fin-sound (suc n) fzero (fsuc y) h = Empty.rec (false≢true h)
eq-fin-sound (suc n) (fsuc x) fzero h = Empty.rec (false≢true h)
eq-fin-sound (suc n) (fsuc x) (fsuc y) h = cong fsuc (eq-fin-sound n x y h)

fromℕ : (n : ℕ) → Fin (suc n)
fromℕ zero = fzero
fromℕ (suc n) = fsuc (fromℕ n)

weaken-fin : (n : ℕ) → Fin n → Fin (suc n)
weaken-fin zero ()
weaken-fin (suc n) fzero = fzero
weaken-fin (suc n) (fsuc x) = fsuc (weaken-fin n x)

-- Exact counterpart of the original literal decoder: an in-range literal
-- denotes its index; any out-of-range input denotes zero.  Every arithmetic
-- use in the normal-form tables is already reduced modulo its bound.
literal : (n : ℕ) → ℕ → Fin (suc n)
literal zero k = fzero
literal (suc n) k with k ≡ᵇ suc n
... | true = fromℕ (suc n)
... | false = weaken-fin (suc n) (literal n k)

Triple : (a b c : ℕ) → Type₀
Triple a b c = Fin a × (Fin b × Fin c)

triple-eqb : {a b c : ℕ} → Triple a b c → Triple a b c → Bool
triple-eqb {a} {b} {c} (x , y , z) (x' , y' , z') =
  eq-fin a x x' and (eq-fin b y y' and eq-fin c z z')

triple-eqb-sound : {a b c : ℕ} (x y : Triple a b c)
  → triple-eqb x y ≡ true → x ≡ y
triple-eqb-sound {a} {b} {c} (x , y , z) (x' , y' , z') h i =
  eq-fin-sound a x x' (fst parts) i ,
  eq-fin-sound b y y' (fst tails) i ,
  eq-fin-sound c z z' (snd tails) i
  where
  parts = both-true (eq-fin a x x') (eq-fin b y y' and eq-fin c z z') h
  tails = both-true (eq-fin b y y') (eq-fin c z z') (snd parts)

all-triples : (a b c : ℕ) → (Triple a b c → Bool) → Bool
all-triples a b c p =
  all-fin a (λ x → all-fin b (λ y → all-fin c (λ z → p (x , y , z))))

all-triples-sound : (a b c : ℕ) (p : Triple a b c → Bool)
  → all-triples a b c p ≡ true → (x : Triple a b c) → p x ≡ true
all-triples-sound a b c p h (x , y , z) =
  all-fin-sound c _ (all-fin-sound b _ (all-fin-sound a _ h x) y) z

-- Recursive finite types avoid indexed-pattern transport warnings.  Their
-- cardinality is certified against Cubical's canonical finite ordinals.
to-ordinal : (n : ℕ) → Fin n → Ordinal.Fin n
to-ordinal zero ()
to-ordinal (suc n) fzero = Ordinal.fzero
to-ordinal (suc n) (fsuc x) = Ordinal.fsuc (to-ordinal n x)

from-ordinal : (n : ℕ) → Ordinal.Fin n → Fin n
from-ordinal zero (x , ())
from-ordinal (suc n) (zero , _) = fzero
from-ordinal (suc n) (suc x , p) = fsuc (from-ordinal n (x , p))

ordinal-section : (n : ℕ) (x : Ordinal.Fin n)
  → to-ordinal n (from-ordinal n x) ≡ x
ordinal-section zero (x , ())
ordinal-section (suc n) (zero , p) =
  Σ≡Prop (λ x → isProp<ᵗ {x} {suc n}) refl
ordinal-section (suc n) (suc x , p) = cong Ordinal.fsuc (ordinal-section n (x , p))

ordinal-retraction : (n : ℕ) (x : Fin n) → from-ordinal n (to-ordinal n x) ≡ x
ordinal-retraction zero ()
ordinal-retraction (suc n) fzero = refl
ordinal-retraction (suc n) (fsuc x) = cong fsuc (ordinal-retraction n x)

ordinal-equiv : (n : ℕ) → Fin n ≃ Ordinal.Fin n
ordinal-equiv n = isoToEquiv
  (iso (to-ordinal n) (from-ordinal n) (ordinal-section n) (ordinal-retraction n))
