{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.SmashConnected where

-- Connectivity of the literal pinned pushout smash. This is obtained
-- from the actual wedge-to-product Blakers--Massey theorem and the
-- actual cofiber connectivity theorem, with all indices explicit.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.HITs.Wedge.Base using (⋁↪)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)

smash-connected : {ℓ : Level} (A B : Pointed ℓ) (n m : ℕ)
  → isConnected (2 + n) (typ A) → isConnected (2 + m) (typ B)
  → isConnected (suc (suc n + suc m)) (typ (A ⋀∙ B))
smash-connected A B n m connected-A connected-B = isConnectedCofib (n + suc m)
  (subst (λ k → isConnectedFun k (⋁↪ {A = A} {B = B})) (+-comm (suc m) (suc n))
    (isConnected⋁↪ connected-A connected-B))

connected-down : {ℓ : Level} {A : Type ℓ} (n m : ℕ)
  → n ≤ m → isConnected m A → isConnected n A
connected-down n m (d , equal) c = isConnectedSubtr n d
  (subst (λ k → isConnected k _) (sym equal) c)
