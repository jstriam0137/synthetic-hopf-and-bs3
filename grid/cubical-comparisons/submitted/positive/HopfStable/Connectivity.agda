{-# OPTIONS --safe --cubical --guardedness #-}
module HopfStable.Connectivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base

-- Library connectivity is indexed by truncation level: isConnected 2
-- means connected, and isConnected 8 S7 expresses 6-connectedness.
loops-connected : {A : Pointed₀} (k n : ℕ)
  → isConnected (k + n) (typ A)
  → isConnected n (typ ((Ω^ k) A))
loops-connected zero n con = con
loops-connected {A = A} (suc k) n con =
  isConnectedPath n
    (loops-connected k (suc n)
      (subst (λ q → isConnected q (typ A)) (sym (+-suc k n)) con)) _ _

connected-pi-contractible : {A : Pointed₀} (k : ℕ)
  → isConnected (k + 2) (typ A) → isContr (π k A)
connected-pi-contractible k con =
  isOfHLevelRetractFromIso 0 setTruncTrunc2Iso (loops-connected k 2 con)

connected-pi'-contractible : {A : Pointed₀} (k : ℕ)
  → isConnected (suc k + 2) (typ A) → isContr (π' (suc k) A)
connected-pi'-contractible {A = A} k con =
  isOfHLevelRetractFromIso 0 (fst (π'Gr≅πGr k A))
    (connected-pi-contractible (suc k) con)
