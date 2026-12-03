{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseConnectivityRange where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Pushout.Base using (Pushout; inr)
open import Cubical.HITs.Truncation using (∣_∣ₕ; isOfHLevelTrunc)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedFun; isConnectedFunCancel';
  isConnectedFunCancel; isConnectedFun→isConnected; isConnected→isConnectedFun; inrConnected)
import HopfInvariantOne.Geometry.Staircase as Stair

-- The overlap may have one degree less connectivity than either arm.
pushout : {A B C : Type₀} (d : ℕ) (f : A → B) (g : A → C) →
  isConnected (suc d) A → isConnected (2 + d) B → isConnected (2 + d) C →
  isConnected (2 + d) (Pushout f g)
pushout d f g ca cb cc = isConnectedFun→isConnected (2 + d) (isConnectedFunCancel inr (λ _ → tt)
  (suc d) (inrConnected (suc d) f g arrow) (isConnected→isConnectedFun (2 + d) cc))
  where
  arrow : isConnectedFun (suc d) f
  arrow = isConnectedFunCancel' f (λ _ → tt) (suc d)
    (isConnected→isConnectedFun (2 + d) cb) (isConnected→isConnectedFun (suc d) ca)

module At (grid : Stair.Grid ℓ-zero) (cap : ℕ) where
  private
    module G = Stair.Grid grid using (D; horizontal; vertical)
    module S = Stair.Construction grid using (Stair; first)
  module With (vertex : (i j d : ℕ) → d + (i + j) ≤ cap → isConnected (2 + d) (typ (G.D i j))) where
    private
      intersection : (n i j d : ℕ) → d + (suc n + (i + j)) ≤ cap →
        isConnected (suc d) (typ (G.D (suc i) (suc (n + j))))
      intersection n i j zero _ = ∣ pt (G.D (suc i) (suc (n + j))) ∣ₕ , isOfHLevelTrunc 1 _
      intersection n i j (suc d) bound = vertex (suc i) (suc (n + j)) d (subst (_≤ cap) eq bound)
        where
        eq : suc d + (suc n + (i + j)) ≡ d + (suc i + suc (n + j))
        eq = solveℕ!
    connected : (n i j d : ℕ) → d + (n + (i + j)) ≤ cap → isConnected (2 + d) (typ (S.Stair n i j))
    connected zero i j d bound = vertex i j d bound
    connected (suc n) i j d bound = pushout d (G.horizontal i (suc (n + j)) .fst)
      ((S.first n (suc i) j ∘∙ G.vertical (suc i) (n + j)) .fst)
      (intersection n i j d bound) (vertex i (suc (n + j)) d (subst (_≤ cap) left bound))
      (connected n (suc i) j d (subst (_≤ cap) tail bound))
      where
      left : d + (suc n + (i + j)) ≡ d + (i + suc (n + j))
      left = solveℕ!
      tail : d + (suc n + (i + j)) ≡ d + (n + (suc i + j))
      tail = solveℕ!
