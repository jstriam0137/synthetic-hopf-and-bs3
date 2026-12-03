{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiberBaseChangeConnectivity where

-- Connectivity is preserved by actual fiberwise base change.  The proof
-- uses the equivalence between a type and the total space of its fibers,
-- followed by the pinned total/fiberwise connectivity theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected

private
  variable
    ℓ : Level

total-fiber-iso : {A B : Type ℓ} (f : A → B) → Iso (Σ[ b ∈ B ] fiber f b) A
Iso.fun (total-fiber-iso f) (b , a , p) = a
Iso.inv (total-fiber-iso f) a = f a , a , refl
Iso.sec (total-fiber-iso f) a = refl
Iso.ret (total-fiber-iso f) (b , a , p) i = p i , a , (λ j → p (i ∧ j))

module BaseChange {A B C : Type ℓ} (u : A → C) (g : C → B) where

  on-fiber : (b : B) → fiber (g ∘ u) b → fiber g b
  on-fiber b (a , p) = u a , p

  private
    source-iso = total-fiber-iso (g ∘ u)
    target-iso = total-fiber-iso g

    total-path : Iso.inv target-iso ∘ (u ∘ Iso.fun source-iso)
      ≡ TotalFun on-fiber
    total-path i (b , a , p) = p i , u a , (λ j → p (i ∧ j))

  fiber-connected : (n : ℕ) → isConnectedFun n u
    → (b : B) → isConnectedFun n (on-fiber b)
  fiber-connected n connected = TotalFunConnected→FunConnected on-fiber n
    (subst (isConnectedFun n) total-path
      (isConnectedComp (Iso.inv target-iso) (u ∘ Iso.fun source-iso) n
        (isEquiv→isConnected _ (isoToIsEquiv (invIso target-iso)) n)
        (isConnectedComp u (Iso.fun source-iso) n connected
          (isEquiv→isConnected _ (isoToIsEquiv source-iso) n))))
