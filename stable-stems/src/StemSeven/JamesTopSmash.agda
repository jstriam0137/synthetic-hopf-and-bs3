{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesTopSmash where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north)
open import Cubical.HITs.SmashProduct using (_⋀_; _⋀∙_; _⋀→∙_)
import Cubical.HITs.Pushout as P
import Cubical.HITs.James.Inductive.Base as I
open import StemSeven.JamesBoundary using (module Stage)

X = S₊∙ 4

Quot : ℕ → Pointed₀
Quot n = P.cofib∙ (I.incl {X∙ = X} {n = n})

cell : (n : ℕ) → Stage.𝕁 (suc n) → typ (Quot n)
cell n = P.inr
wall : (n : ℕ) (w : Stage.𝕁 n) → pt (Quot n) ≡ cell n (I.incl w)
wall n = P.push

module Prefix (n : ℕ) where
  private
    μ : S₊ 4 → typ (Quot n) → typ (Quot (suc n))
    μ x (P.inl tt) = P.inl tt
    μ x (P.inr w) = P.inr (x I.∷ w)
    μ x (P.push u i) = (wall (suc n) (x I.∷ u) ∙ cong (cell (suc n)) (I.incl∷ x u)) i

    zero : (q : typ (Quot n)) → P.inl tt ≡ μ north q
    zero (P.inl tt) = refl
    zero (P.inr w) = wall (suc n) w ∙ cong (cell (suc n)) (I.unit w)
    zero (P.push u i) = (_▷_ {A = λ i → pt (Quot (suc n)) ≡ μ north (P.push u i)} (λ i j → μ north (P.push u (i ∧ j))) bridge) i
      where
      bridge : (wall (suc n) (north I.∷ u) ∙ cong (cell (suc n)) (I.incl∷ north u)) ≡
        (wall (suc n) (I.incl u) ∙ cong (cell (suc n)) (I.unit (I.incl u)))
      bridge k = wall (suc n) (I.unit u (~ k)) ∙ cong (cell (suc n)) (I.coh u (~ k))

  prefix : (X ⋀∙ Quot n) →∙ Quot (suc n)
  fst prefix (P.inl tt) = P.inl tt
  fst prefix (P.inr (x , w)) = μ x w
  fst prefix (P.push (P.inl x) i) = P.inl tt
  fst prefix (P.push (P.inr w) i) = zero w i
  fst prefix (P.push (P.push tt j) i) = P.inl tt
  snd prefix = refl

letter : X →∙ Quot 0
letter = (λ z → P.inr (z I.∷ I.[])) , sym (wall 0 I.[] ∙ cong (cell 0) (I.unit I.[]))

Double = X ⋀∙ X
Triple = X ⋀∙ Double

double : Double →∙ Quot 1
double = Prefix.prefix 0 ∘∙ (idfun∙ X ⋀→∙ letter)

triple : Triple →∙ Quot 2
triple = Prefix.prefix 1 ∘∙ (idfun∙ X ⋀→∙ double)

products : S₊ 4 × (S₊ 4 × S₊ 4) → typ Triple
products (x , y , z) = P.inr (x , P.inr (y , z))

top-word : (x y z : S₊ 4) →
  fst triple (products (x , y , z)) ≡ P.inr (x I.∷ (y I.∷ (z I.∷ I.[])))
top-word x y z = refl
