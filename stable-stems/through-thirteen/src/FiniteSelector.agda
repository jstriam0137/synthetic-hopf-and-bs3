{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiniteSelector where

-- A mere enumeration does not choose an element of a finite type.
-- It does suffice if a specified invariant separates the candidates.
-- The invariant may be nonlinear and need only separate this fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using
  (_≤_; ≤-antisym; ≤-refl; ≤-trans; splitℕ-≤; <-weaken; isProp≤)
open import Cubical.Data.Nat.Order.Inductive using (module Minimal)
open import Cubical.Data.Fin.Base using (Fin; fsuc; fzero; toℕ-injective)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (Dec)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T

module Least {X : Type₀} (key : X → ℕ) where
  private
    Minimum : (n : ℕ) → (Fin n → X) → Type₀
    Minimum n f = Σ[ x ∈ X ] ((i : Fin n) → key x ≤ key (f i))

    search : (n : ℕ) (f : Fin (suc n) → X) → Minimum (suc n) f
    search zero f = f fzero , λ { (zero , _) → ≤-refl ; (suc _ , p) → Empty.rec p }
    search (suc n) f with search n (λ i → f (fsuc i))
    ... | x , m with splitℕ-≤ (key (f fzero)) (key x)
    ... | inl p = f fzero , λ { (zero , _) → ≤-refl ; (suc j , q) → ≤-trans p (m (j , q)) }
    ... | inr p = x , λ { (zero , _) → <-weaken p ; (suc j , q) → m (j , q) }

  Point = Σ[ x ∈ X ] ((y : X) → key x ≤ key y)

  module At (separates : (x y : X) → key x ≡ key y → x ≡ y) where
    private
      unique : isProp Point
      unique (x , m) (y , p) = Σ≡Prop (λ _ → isPropΠ λ _ → isProp≤)
        (separates x y (≤-antisym (m y) (p x)))

      from : (n : ℕ) → Fin (suc n) ≃ X → Point
      from n e = let x , m = search n (fst e)
        in x , λ y → subst (λ u → key x ≤ key u) (secEq e y) (m (invEq e y))

    choose : (n : ℕ) → T.∥ Fin (suc n) ≃ X ∥₁ → Point
    choose n = T.rec unique (from n)

-- The dual method needs only a sequence that hits the desired
-- predicate, with no bound or witness for when it does.
module Scan {X : Type₀} (f : ℕ → X) (P : X → Type₀)
  (prop : (x : X) → isProp (P x)) (test : (x : X) → Dec (P x)) where
  Hit = Σ[ n ∈ ℕ ] P (f n)
  first : T.∥ Hit ∥₁ → Hit
  first m = Minimal.Least→ (T.rec (Minimal.isPropΣLeast (λ n → prop (f n)))
    (Minimal.→Least (λ n → test (f n))) m)
