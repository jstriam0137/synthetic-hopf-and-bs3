{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.PathChains where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Base
open import Cubical.Data.Unit

private
  variable
    ℓ ℓ' : Level
    X : Type ℓ

-- Both the intermediate vertices and their connecting paths are present.
-- Fixing all vertices to a basepoint before contraction would invalidate
-- the argument for a general loop space.
Chain : ∀ {ℓ} {X : Type ℓ} (n : ℕ) (x : X) → Type ℓ
Chain zero x = Unit*
Chain (suc n) x = Σ[ p ∈ singl x ] Chain n (fst p)

identity-chain : {X : Type ℓ} (n : ℕ) (x : X) → Chain n x
identity-chain zero x = tt*
identity-chain (suc n) x = (x , refl) , identity-chain n x

chain-contractible : {X : Type ℓ} (n : ℕ) (x : X) → isContr (Chain n x)
chain-contractible zero x = isContrUnit*
chain-contractible (suc n) x =
  isContrΣ (isContrSingl x) (λ p → chain-contractible n (fst p))

chain-center : {X : Type ℓ} (n : ℕ) (x : X)
  → fst (chain-contractible n x) ≡ identity-chain n x
chain-center zero x = refl
chain-center (suc n) x i = (x , refl) , chain-center n x i

chain-contractible-at-identity : {X : Type ℓ} (n : ℕ) (x : X) → isContr (Chain n x)
chain-contractible-at-identity n x .fst = identity-chain n x
chain-contractible-at-identity n x .snd c =
  sym (chain-center n x) ∙ snd (chain-contractible n x) c

-- Evaluation at the identity string is an equivalence for arbitrary
-- type-valued families, not merely proposition-valued ones.
evaluation-equiv : {X : Type ℓ} {n : ℕ} {x : X} (P : Chain n x → Type ℓ')
  → ((c : Chain n x) → P c) ≃ P (identity-chain n x)
evaluation-equiv {n = n} {x = x} P =
  Π-contractDom (chain-contractible-at-identity n x)

extend-coherence : {X : Type ℓ} {n : ℕ} {x : X} (P : Chain n x → Type ℓ')
  → P (identity-chain n x) → (c : Chain n x) → P c
extend-coherence P = invEq (evaluation-equiv P)

extend-coherence-normalization : {X : Type ℓ} {n : ℕ} {x : X}
  (P : Chain n x → Type ℓ') (z : P (identity-chain n x))
  → extend-coherence P z (identity-chain n x) ≡ z
extend-coherence-normalization P z = secEq (evaluation-equiv P) z

NormalizedSections : {X : Type ℓ} {n : ℕ} {x : X} (P : Chain n x → Type ℓ')
  → P (identity-chain n x) → Type (ℓ-max ℓ ℓ')
NormalizedSections P z = fiber (fst (evaluation-equiv P)) z

normalized-sections-contractible : {X : Type ℓ} {n : ℕ} {x : X}
  (P : Chain n x → Type ℓ') (z : P (identity-chain n x))
  → isContr (NormalizedSections P z)
normalized-sections-contractible P z =
  snd (evaluation-equiv P) .equiv-proof z

-- Parallel normalized cells admit fillers at every finite dimension.
-- The domain of this statement is the complete normalized-section type.
Boundaries : (n : ℕ) → Type ℓ → Type ℓ
Boundaries zero A = A
Boundaries (suc n) A = (a b : A) → Boundaries n (a ≡ b)

fill-boundaries : (n : ℕ) {A : Type ℓ} → isContr A → Boundaries n A
fill-boundaries zero c = fst c
fill-boundaries (suc n) c a b = fill-boundaries n (isContr→isContrPath c a b)

normalized-fillers : {X : Type ℓ} {n : ℕ} {x : X}
  (P : Chain n x → Type ℓ') (z : P (identity-chain n x))
  (depth : ℕ) → Boundaries depth (NormalizedSections P z)
normalized-fillers P z depth = fill-boundaries depth (normalized-sections-contractible P z)
