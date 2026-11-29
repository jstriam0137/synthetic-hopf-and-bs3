{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.MapComponent where

-- A component of maps from a simply connected space to a simply
-- connected 2-type is determined by evaluation at any point, whenever
-- its pointed mapping spaces are sets.  The required connectivity
-- and fibre bounds are proved for the literal evaluation map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
import Cubical.Functions.Fibration as Fibration
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∥_∥_; ∣_∣ₕ)
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import SyntheticGeometry.TruncatedMaps using (truncated-composite)
open import SyntheticGeometry.BS3.Polar.CircleTruncation using (pointed-maps-set)

connected-truncated-asymmetric : {ℓ ℓ' : Level} (n : ℕ)
  {X : Type ℓ} {Y : Type ℓ'} (f : X → Y)
  → isOfHLevelFun n f → isConnected n X → isConnected (suc n) Y → isEquiv f
connected-truncated-asymmetric n f truncated cx cy .equiv-proof y =
  isOfHLevelRespectEquiv 0 (Trunc.truncIdempotent≃ n (truncated y))
    (isConnectedFunCancel' f (λ _ → tt) n
      (isConnected→isConnectedFun (suc n) cy) (isConnected→isConnectedFun n cx) y)

module Evaluation {ℓ ℓ' : Level} (V : Type ℓ) (T : Type ℓ')
  (connected-V : isConnected 3 V) (connected-T : isConnected 3 T)
  (truncated-T : isOfHLevel 4 T) (d : ∥ (V → T) ∥ 2) where

  Classes : Type (ℓ-max ℓ ℓ')
  Classes = Σ[ f ∈ (V → T) ] ∣ f ∣ₕ ≡ d

  classes-connected : isConnected 2 Classes
  classes-connected = truncation-unit-connected 2 d

  evaluate : (x : V) → Classes → T
  evaluate x f = f .fst x

  private
    projection-truncated : isOfHLevelFun 2 (fst {B = λ f → ∣ f ∣ₕ ≡ d})
    projection-truncated f = isOfHLevelRespectEquiv 2
      (invEquiv (Fibration.fiberEquiv (λ f → ∣ f ∣ₕ ≡ d) f))
      (isProp→isSet (Trunc.isOfHLevelTrunc 2 _ _))

    full-evaluation-truncated : (x : V) → isOfHLevelFun 2 (λ (f : V → T) → f x)
    full-evaluation-truncated x y = pointed-maps-set (V , x) (T , y) connected-V truncated-T

  evaluate-is-equiv : (x : V) → isEquiv (evaluate x)
  evaluate-is-equiv x = connected-truncated-asymmetric 2 (evaluate x)
    (truncated-composite 2 fst (λ (f : V → T) → f x)
      projection-truncated (full-evaluation-truncated x)) classes-connected connected-T

  anchor-evaluation : (x : V) → Classes ≃ T
  anchor-evaluation x = evaluate x , evaluate-is-equiv x
