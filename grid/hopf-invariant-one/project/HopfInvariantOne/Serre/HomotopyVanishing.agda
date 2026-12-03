{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.HomotopyVanishing where

-- Explicit connectivity/truncation bounds for the actual iterated loop
-- and set-truncated homotopy-group definitions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; +-comm)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base using (π)
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)
import Cubical.HITs.SetTruncation as ST

loops-connected : {ℓ : Level} (A : Pointed ℓ) (q k : ℕ)
  → isConnected (q + k) (typ A) → isConnected k (typ ((Ω^ q) A))
loops-connected A zero k connected = connected
loops-connected A (suc q) k connected = isConnectedPath k
  (loops-connected A q (suc k)
    (subst (λ d → isConnected d (typ A)) (sym (+-suc q k)) connected)) _ _

loops-truncated : {ℓ : Level} (A : Pointed ℓ) (q k : ℕ)
  → isOfHLevel (q + k) (typ A) → isOfHLevel k (typ ((Ω^ q) A))
loops-truncated A zero k truncated = truncated
loops-truncated A (suc q) k truncated = isOfHLevelPath' k
  (loops-truncated A q (suc k)
    (subst (λ d → isOfHLevel d (typ A)) (sym (+-suc q k)) truncated)) _ _

connected-homotopy-contractible : {ℓ : Level} (A : Pointed ℓ) (q : ℕ)
  → isConnected (2 + q) (typ A) → isContr (π q A)
connected-homotopy-contractible A q connected =
  isOfHLevelRetractFromIso 0 setTruncTrunc2Iso
    (loops-connected A q 2
      (subst (λ d → isConnected d (typ A)) (+-comm 2 q) connected))

truncated-homotopy-contractible : {ℓ : Level} (A : Pointed ℓ) (q : ℕ)
  → isOfHLevel (1 + q) (typ A) → isContr (π q A)
truncated-homotopy-contractible A q truncated = ST.isContr→isContrSetTrunc
  (pt ((Ω^ q) A) , loops-truncated A q 1
    (subst (λ d → isOfHLevel d (typ A)) (+-comm 1 q) truncated)
      (pt ((Ω^ q) A)))
