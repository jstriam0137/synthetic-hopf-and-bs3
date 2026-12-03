{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ConnectivityFromBottomGroup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr')
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π; Iso-πΩ-π)
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (deloop-connected-type)

raise : {ℓ : Level} (n : ℕ) (X : Pointed ℓ)
  → isConnected (suc n) (typ X) → isContr (π n X) → isConnected (suc (suc n)) (typ X)
raise zero X conn trivial = isOfHLevelRetractFromIso 0 (invIso setTruncTrunc2Iso) trivial
raise (suc n) X conn trivial = deloop-connected-type (suc (suc n)) X
  (isConnectedSubtr' n 2 conn)
  (raise n (Ω X) (isConnectedPath (suc n) conn _ _)
    (isOfHLevelRetractFromIso 0 (Iso-πΩ-π n) trivial))
