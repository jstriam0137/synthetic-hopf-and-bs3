{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module VerifyInvariantFactors where

-- Closed invariant-factor equivalences, including the marked stable basis.
import InvariantFactors
import VerifyFourteen
import VerifyFifteen
open import FifteenComplete public using (module IntegralSphere; module IntegralSection)

module Fourteen = InvariantFactors.Fourteen VerifyFourteen.diagonal
module Fifteen = InvariantFactors.Fifteen VerifyFifteen.diagonal
