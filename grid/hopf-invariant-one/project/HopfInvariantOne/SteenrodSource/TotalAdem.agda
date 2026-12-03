{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.TotalAdem where

open import Cubical.Foundations.Prelude
open import HopfInvariantOne.SteenrodSource.AdemCoefficientWords using (coefficient-Adem)
import HopfInvariantOne.SteenrodSource.TotalAdemFromWords as Bridge

-- The concrete instance: no Adem law, word identity or operation law is
-- a parameter. These are the existing source-defined total squares.
module Construction {ℓ} (A : Type ℓ) where
  module Proven = Bridge.Construction A coefficient-Adem
  open Proven public using (laws; action; total-Adem; on-component; on-representative)
