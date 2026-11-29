{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.FiniteDimensions where

-- Finite choice is a theorem for actual finite sets.  It preserves
-- dimension under finite covers and under a finite disjoint union.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base
import Cubical.Data.FinSet.FiniteChoice as Choice
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.DimensionFibrations as DF

private
  variable ℓA ℓB ℓP : Level

finite-dimension : {A : Type ℓA} → isFinSet A → D.Dimension ℓP 0 A
finite-dimension {A = A} finite P connected =
  Choice.choice (A , finite) P (λ a → D.inhabited (connected a))

finite-sections-connected : {A : Type ℓA} (finite : isFinSet A) (n : ℕ)
  (P : A → Type ℓP) → ((a : A) → isConnected (1 + n) (P a))
  → isConnected (1 + n) ((a : A) → P a)
finite-sections-connected finite n P connected = DF.sections-connected 0 n
  (finite-dimension finite) P
  (λ a → subst (λ k → isConnected k (P a))
    (sym (+-suc n 0 ∙ cong suc (+-zero n))) (connected a))

finite-cover : {A : Type ℓA} (B : A → Type ℓB) (n : ℕ)
  → ((a : A) → isFinSet (B a)) → D.Dimension (ℓ-max ℓB ℓP) n A
  → D.Dimension ℓP n (Σ A B)
finite-cover B n finite dimension = subst (λ k → D.Dimension _ k (Σ _ B))
  (+-zero n) (DF.sigma-dimension n 0 dimension (λ a → finite-dimension (finite a)))

finite-sum : {A : Type ℓA} (finite : isFinSet A) (B : A → Type ℓB) (n : ℕ)
  → ((a : A) → D.Dimension ℓP n (B a)) → D.Dimension ℓP n (Σ A B)
finite-sum finite B n dimensions = DF.sigma-dimension 0 n (finite-dimension finite) dimensions
