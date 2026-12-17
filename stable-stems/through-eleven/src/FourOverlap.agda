{-# OPTIONS --safe --cubical --guardedness #-}
module FourOverlap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Fin.Base using (Fin; fsuc; fzero)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.BoundExhaustion using (exhausts)
open import StemThree.BoundTransfers using (isomorphism-bound; fin-bound)

private
  cons : {n : ℕ} {P : Fin (suc n) → Type₀} → P fzero →
    ((i : Fin n) → P (fsuc i)) → (i : Fin (suc n)) → P i
  cons a f (zero , tt) = a
  cons a f (suc i , p) = f (i , p)

  -- Collect one witness at each index, allowing any step to return R early.
  collect : {n : ℕ} {R : Type₀} (P : Fin n → Type₀) →
    ((i : Fin n) → (P i → R) → R) → (((i : Fin n) → P i) → R) → R
  collect {zero} P step finish = finish (λ ())
  collect {suc n} P step finish = step fzero λ p →
    collect {n} (λ i → P (fsuc i)) (λ i → step (fsuc i))
      (λ ps → finish (cons {P = P} p ps))

-- Distinct values indexed by X admit Q-lifts through g. If all lifts
-- came from y, their indices would exhaust X, including the forbidden o.
-- The two alternatives need not be disjoint, and g need not be injective.
finite-overlap : {n : ℕ} {X Y Z : Type₀} (e : Iso (Fin n) X) (o : X)
  (f : X → Z) (y : X → Y) (g : Y → Z) (P Q : Y → Type₀) →
  ((i j : X) → f i ≡ f j → i ≡ j) →
  ((i : X) → g (y o) ≡ f i → ⊥) →
  ((i : X) → T.∥ Σ[ b ∈ Y ] (Q b × (g b ≡ f i)) ∥₁) →
  ((b : Y) → T.∥ Σ[ i ∈ X ] y i ≡ b ∥₁ ⊎ P b) →
  T.∥ Σ[ b ∈ Y ] (Q b × P b) ∥₁
finite-overlap {n} {X} {Y} e o f y g P Q inject avoid lifts classify =
  collect {n} Hit step finish
  where
  Goal = T.∥ Σ[ b ∈ Y ] (Q b × P b) ∥₁

  Hit : Fin n → Type₀
  Hit i = Σ[ j ∈ X ] g (y j) ≡ f (Iso.fun e i)

  step : (i : Fin n) → (Hit i → Goal) → Goal
  step i next = T.rec T.squash₁ (λ { (b , q , path) →
    Sum.rec (T.rec T.squash₁ (λ { (j , d) → next (j , cong g d ∙ path) }))
      (λ p → T.∣ b , q , p ∣₁) (classify b) }) (lifts (Iso.fun e i))

  finish : ((i : Fin n) → Hit i) → Goal
  finish hits = T.rec T.squash₁ (λ { (i , same) →
    Empty.rec (avoid (Iso.fun e i)
      (cong (λ j → g (y j)) (sym same) ∙ snd (hits i))) })
    (exhausts {m = n} {X = X} (isomorphism-bound {m = n} e (fin-bound n))
      (λ i → fst (hits i)) distinct o)
    where
    distinct : {i j : Fin n} → fst (hits i) ≡ fst (hits j) → i ≡ j
    distinct {i} {j} d = sym (Iso.ret e i) ∙ cong (Iso.inv e)
      (inject (Iso.fun e i) (Iso.fun e j)
        (sym (snd (hits i)) ∙ cong (λ k → g (y k)) d ∙ snd (hits j))) ∙ Iso.ret e j

Plane : Type₀
Plane = Fin 2 × Fin 2

origin : Plane
origin = (0 , tt) , (0 , tt)

four-overlap : {Y Z : Type₀} (f : Plane → Z) (y : Plane → Y) (g : Y → Z)
  (P Q : Y → Type₀) →
  ((i j : Plane) → f i ≡ f j → i ≡ j) →
  ((i : Plane) → g (y origin) ≡ f i → ⊥) →
  ((i : Plane) → T.∥ Σ[ b ∈ Y ] (Q b × (g b ≡ f i)) ∥₁) →
  ((b : Y) → T.∥ Σ[ i ∈ Plane ] y i ≡ b ∥₁ ⊎ P b) →
  T.∥ Σ[ b ∈ Y ] (Q b × P b) ∥₁
four-overlap = finite-overlap {n = 4} (invIso (Iso-Fin×Fin-Fin· {2} {2})) origin
