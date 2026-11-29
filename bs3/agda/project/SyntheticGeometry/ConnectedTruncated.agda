{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.ConnectedTruncated where

-- A map with n-truncated fibres between (suc n)-connected types is
-- an equivalence.  The proof uses the cartesian truncation square,
-- not an assumed separated-modality or descent interface.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Functions.Fibration as Fibration using ()
open import Cubical.HITs.Truncation as Trunc
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.ConnectedCover

private
  variable
    ℓ ℓ' : Level

connected-truncated-is-equiv : (n : ℕ)
  {X : Type ℓ} {Y : Type ℓ'} (f : X → Y)
  → isOfHLevelFun n f
  → isConnected (suc n) X → isConnected (suc n) Y
  → isEquiv f
connected-truncated-is-equiv n f truncated connected-X connected-Y .equiv-proof y =
  isOfHLevelRespectEquiv 0 (invEquiv (M.fibre-equiv y))
    (isContrΣ connected-X
      (λ b → isContr→isContrPath connected-Y (Trunc.map f b) ∣ y ∣ₕ))
  where
  module M = TruncatedMap n f truncated

cover-projection-truncated : (n : ℕ) {X : Type ℓ}
  (b : ∥ X ∥ (suc n))
  → isOfHLevelFun n (fst {A = X} {B = λ x → ∣ x ∣ₕ ≡ b})
cover-projection-truncated n b x =
  isOfHLevelRespectEquiv n
    (invEquiv (Fibration.fiberEquiv (λ x → ∣ x ∣ₕ ≡ b) x))
    (isOfHLevelPath' n (isOfHLevelTrunc (suc n)) ∣ x ∣ₕ b)
