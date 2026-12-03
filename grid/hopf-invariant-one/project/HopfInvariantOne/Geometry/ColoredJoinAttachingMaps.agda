{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinAttachingMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
import Cubical.Data.Sum.Base as S
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence using (Label; read)

ConeSpace : Type₀ → Type₀
ConeSpace X = Pushout {A = X} (λ x → x) (λ _ → tt)
cone-fun : {X Y : Type₀} → (X → Y) → ConeSpace X → ConeSpace Y
cone-fun f (inl x) = inl (f x)
cone-fun f (inr tt) = inr tt
cone-fun f (push x i) = push (f x) i

record BoundaryPair (s : ℕ) : Type₁ where
  field
    boundary : Type₀
    into : boundary → Disk s
open BoundaryPair public

cone-pair : ∀ {s} → BoundaryPair s → BoundaryPair (suc s)
boundary (cone-pair K) = Pushout (into K) (inl {f = λ (x : boundary K) → x} {g = λ _ → tt})
into (cone-pair K) (inl h) = inl h
into (cone-pair K) (inr a) = cone-fun (into K) a
into (cone-pair K) (push b i) = inl (into K b)

pair : (s : ℕ) → BoundaryPair s
boundary (pair zero) = ⊥
into (pair zero) ()
pair (suc s) = cone-pair (pair s)

record Attachment (A : Sequence) (s : ℕ) (χ : Disk s → Stage A (suc s)) : Type₀ where
  field
    attach : boundary (pair s) → Stage A s
    square : (b : boundary (pair s)) → χ (into (pair s) b) ≡ step A s (attach b)
open Attachment public

attachment : (ps : Colors) (s : ℕ) (l : Label ps s) → Attachment (skeleton ps) s (read ps s l)
attach (attachment ps zero l) ()
square (attachment ps zero l) ()
attach (attachment (P ∷ ps) (suc s) (S.inl u , z)) b = inl (attach (attachment ps (suc s) (u , z)) b)
square (attachment (P ∷ ps) (suc s) (S.inl u , z)) b = cong inl (square (attachment ps (suc s) (u , z)) b)
attach (attachment (P ∷ ps) (suc s) (S.inr u , z , p)) (inl h) = inl (cell ps s u z h)
attach (attachment (P ∷ ps) (suc s) (S.inr u , z , p)) (inr (inl b)) = inl (step (skeleton ps) s (attach (attachment ps s (u , z)) b))
attach (attachment (P ∷ ps) (suc s) (S.inr u , z , p)) (inr (inr tt)) = inr p
attach (attachment (P ∷ ps) (suc s) (S.inr u , z , p)) (inr (push b k)) = push (attach (attachment ps s (u , z)) b , p) k
attach (attachment (P ∷ ps) (suc s) (S.inr u , z , p)) (push b k) = inl (square (attachment ps s (u , z)) b k)
square (attachment (P ∷ ps) (suc s) (S.inr u , z , p)) (inl h) = refl
square (attachment (P ∷ ps) (suc s) (S.inr u , z , p)) (inr (inl b)) =
  cong (λ a → inl (step (skeleton ps) (suc s) a)) (square (attachment ps s (u , z)) b)
square (attachment (P ∷ ps) (suc s) (S.inr u , z , p)) (inr (inr tt)) = refl
square (attachment (P ∷ ps) (suc s) (S.inr u , z , p)) (inr (push b k)) j =
  push (square (attachment ps s (u , z)) b j , p) k
square (attachment (P ∷ ps) (suc s) (S.inr u , z , p)) (push b k) j =
  inl (step (skeleton ps) (suc s) (square (attachment ps s (u , z)) b (k ∧ j)))
