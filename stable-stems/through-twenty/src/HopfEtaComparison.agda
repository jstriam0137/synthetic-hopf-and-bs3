{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HopfEtaComparison where

-- Compare the two suspension conventions for η, retaining the
-- dimensions until the final comparison in a fixed pointed mapping space.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import LowProducts using (η)
open import TenSquareEta using (module Hopf)
open import IndexedSuspension using (pack; raise)

abstract
  same : (k : ℕ) → pack (suc (k + 2)) (suc (k + 1)) (η k)
    ≡ pack (3 + k) (2 + k) (Hopf.eta (suc k))
  same zero = refl
  same (suc k) = cong raise (same k)
