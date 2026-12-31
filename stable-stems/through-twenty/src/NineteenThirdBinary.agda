{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenThirdBinary where

-- The full 2-primary subgroup of π₂₂(S³).
open import Cubical.Foundations.Prelude
open import NineteenThirdUpper using (Incoming; c; module Bit)
open import NineteenMuLift using (RhoLift)
open import NineteenThirdTransition using (small; result)
open import NineteenThirdNonzero using (live)
import NineteenThirdUpper as Upper
import NineteenThirdChart as Chart

module From (bound : small) (order : Incoming) (rho : RhoLift) where
  private
    t = result bound
    module A = Upper.Given (fst t) (snd (snd t)) order
    module D = Chart.Given (A.upper 2) (fst (snd t)) (live rho (snd (snd t)))
  open A public using (upper; reduced)
  open D public using (exists; module With)
