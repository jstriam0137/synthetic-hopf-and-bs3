{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteSurjections where

-- A quotient of a finite set need not come with decidable equality.
-- Pigeonhole applied to an orbit still makes an injective self-map
-- surjective. No decision procedure on the quotient enters the proof.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; compEquiv; invEquiv; fiber)
open import Cubical.Functions.Surjection using (_↠_; isSurjection; compSurjection; isEquiv→isSurjection)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Fin.Base using (Fin; fsuc; toℕ-injective)
open import Cubical.Data.Fin.Properties using (pigeonhole-special)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
open import Cubical.Data.FinSet.FiniteChoice using (choice)
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T

Covered : Type₀ → Type₀
Covered X = T.∥ Σ[ n ∈ ℕ ] Fin n ↠ X ∥₁

Injective : {X Y : Type₀} → (X → Y) → Type₀
Injective f = ∀ x y → f x ≡ f y → x ≡ y

abstract
  along : {X Y : Type₀} (f : X → Y) → isSurjection f → Covered X → Covered Y
  along f s = T.map λ { (n , g) → n , compSurjection g (f , s) }

  via : {X Y : Type₀} → X ≃ Y → Covered X → Covered Y
  via (f , e) = along f (isEquiv→isSurjection e)

  finite : {X : Type₀} → isFinSet X → Covered X
  finite (n , h) = T.map (λ e → let v = invEquiv (compEquiv e (SumFin≃Fin n)) in n , fst v , isEquiv→isSurjection (snd v)) h

private
  module Orbit {X : Type₀} (f : X → X) (h : Injective f) (x : X) where
    at : ℕ → X
    at zero = x
    at (suc n) = f (at n)

    cycle : (n : ℕ) (i j : Fin n) → ¬ i ≡ j → at (fst i) ≡ at (fst j) → fiber f x
    cycle (suc n) (0 , _) (0 , _) d _ = Empty.rec (d (toℕ-injective {k = suc n} refl))
    cycle (suc n) (0 , _) (suc j , _) _ p = at j , sym p
    cycle (suc n) (suc i , _) (0 , _) _ p = at i , p
    cycle (suc n) (suc i , a) (suc j , b) d p = cycle n (i , a) (j , b)
      (λ t → d (cong (fsuc {k = n}) t)) (h _ _ p)

    preimage : (n : ℕ) → Fin n ↠ X → T.∥ fiber f x ∥₁
    preimage n (g , u) = T.map (λ v →
        let i , j , d , p = pigeonhole-special {n = n} (fst ∘ v)
        in cycle (suc n) i j d (sym (snd (v i)) ∙ cong g p ∙ snd (v j)))
      (choice (Fin (suc n) , suc n , T.∣ invEquiv (SumFin≃Fin (suc n)) ∣₁)
        (λ i → fiber g (at (fst i))) (λ i → u (at (fst i))))

abstract
  self : {X : Type₀} → Covered X → (f : X → X) → Injective f → isSurjection f
  self a f h x = T.rec T.squash₁ (λ { (n , v) → Orbit.preimage f h x n v }) a

  cancel : {X Y : Type₀} → Covered X → (f : X → Y) (g : Y → X) →
    Injective f → Injective g → isSurjection f
  cancel a f g i j y = T.map (λ { (x , p) → x , j _ _ p })
    (self a (g ∘ f) (λ u v p → i u v (j _ _ p)) (g y))
