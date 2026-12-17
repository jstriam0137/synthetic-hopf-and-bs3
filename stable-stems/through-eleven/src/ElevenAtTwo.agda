{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenAtTwo where

-- Entry point for the suspension calculations and the two-primary tests.
-- The earlier odd calculations and all of stem ten remain accessible.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import Cubical.Data.Int.Base
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import StemSeven.TorsionTransfer using (compose; two)
open import ThreeByThree using (Period)
open import ElevenStability public
open import EleventhDescent using (A)
open import MuProduct public using (μη²; μη²-computes; μη²-twice)
import StemSeven.TorsionTransfer as Transfer
import ElevenReversal
import ElevenTwoBound
import EleventhSixthKernel
import FifthImage
import EtaOddLift
import EtaKernelTests
import SixthCriterion
import NineNu
import TwelveHopf
import ZetaDescent

module Upper where
  open ElevenTwoBound public
module At = SixthCriterion.At
module Fifth where
  open FifthImage public
module Sixth where
  open SixthCriterion public
module Ninth where
  open NineNu public
module Twelfth where
  open TwelveHopf public
module Bracket where
  open ElevenReversal public
module Suspension where
  open ZetaDescent public

-- One integral result also compares torsion of *every* odd exponent,
-- with the actual eightfold suspension as underlying homomorphism.
abstract
  kernel-four : (x : fst A) → isInKer stabilize x → Period 4 A x
  kernel-four x q = EleventhSixthKernel.sharp-twice x (NineNu.reflect x q)

module Odd (r : ℕ) where
  p = suc (2 · r)
  module T = Transfer.At (π'-comm 14 {A = S₊∙ 5}) (π'-comm 22 {A = S₊∙ 13}) stabilize p
  module K = T.Kernel 4 (compose {m = 2} {n = 2} (two r) (two r)) kernel-four
  open T public using (module X; module Y; restriction)
  open K.Cover 2 (two r) (λ y → onto (Cubical.Data.Int.Base.pos 2 ℤ[ Stable ]· y)) public using (equivalence)

open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
import ElevenSevenKernel

eight : GroupEquiv Source ElevenSevenKernel.B
eight = compGroupEquiv seven ElevenSevenKernel.seven
