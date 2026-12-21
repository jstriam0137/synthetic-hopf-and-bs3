{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TerminalOrder where

-- A concrete choice in the 9-torsion. Proving that it has exact
-- order nine is equivalent to excluding zero from the full bracket.
open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ThreeByThree using (Period)
open import ElevenStability using (Stable)
open import ElevenThreePrimary using (Root)
open import TerminalReadout using (G)
open import PolarizedBracket using (A; B; three; killed; module V; selected; candidate)
import TerminalProjection as P
import TerminalResidue
import CubicGenerator
import ElevenCanonicalTwo

module Coset = TerminalResidue.For A B three killed

z : fst Stable
z = P.z selected

residue : fst G
residue = pos 168 ℤ[ G ]· selected

abstract
  nine : Period 9 Stable z
  nine = P.killed selected

  read : (x : fst G) → V.Member x ≡ (pos 168 ℤ[ G ]· x ≡ residue)
  read = Coset.exact candidate

  zero-test : Period 3 Stable z ≡ V.Member (1π' 29)
  zero-test = P.criterion selected ∙ sym (Coset.zero candidate)

  any : (x : V.Candidate) → Period 3 Stable (P.z (fst x)) ≡ Period 3 Stable z
  any x = P.criterion (fst x) ∙ sym (Coset.zero x) ∙ sym zero-test

Nonzero = ¬ V.Member (1π' 29)

root : Nonzero → Root
root h = CubicGenerator.from-order (z , nine , λ p → h (transport zero-test p))

module Charts (h : Nonzero) = ElevenCanonicalTwo.Integral (root h)
