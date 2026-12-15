{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowMooreMu where

-- An inhabited family of representatives S¹² → S³, each killed by 2.
-- The extension λ and coextension γ are kept as pointed maps so the
-- James invariants can be computed without any choice of representatives.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (four-three; seven-three; eight-three; ten-three)
open import SuspendedEtaChain using (η₃)
open import LowMooreAdjoint using (S; s)
open import LowMooreSource public using (K; ν′; ν₅; top)
import LowMooreSource as Source
import LowMooreAttach as A
import LowMooreFamily
import MuAnnihilate
import MuEta

private
  module Inputs = A.Input seven-three eight-three ten-three η₃ MuEta.null
  two-η : pos 2 ℤ[ π'Gr 3 (S₊∙ 3) ]· ∣ η₃ ∣₂ ≡ 1π' 4
  two-η = Chart.period 1 (π'Gr 3 (S₊∙ 3)) four-three ∣ η₃ ∣₂

module Family = LowMooreFamily.Given η₃ two-η ν′ Source.Coextension Source.Coextension.v MuAnnihilate.kill

Candidate = Family.Candidate

module Candidate (c : Candidate) where
  open Family.Candidate c public
  open Source.Coextension coextension public using (lift-v)

abstract
  exists : PT.∥ Candidate ∥₁
  exists = Family.combine (Inputs.extend ν′ Source.four) Source.coextension
