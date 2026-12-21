{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthStable where

-- Unconditional twelfth-stem results, with the detected class in
-- reduced cohomology and the actual suspension and section maps.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import TripleGenerator
import LoopExtension
import TwelfthResult
import TwelfthWhitehead

module Proof = TwelfthResult.From LoopExtension.extend
open Proof public using (nonzero; lower-read; upper-read; base; stable; section; module Next)
open import TwelfthIntegral public using (seven; eight; nine)
open import TwelfthTenChart public using (ten; at-one; zero)

X = Ω (Ω (Ω (S₊∙ 13)))
abstract
  detected : TwelfthWhitehead.Witness
  detected = TripleGenerator.choose Proof.square

  u : coHomRed 20 ℤ/2 X
  u = fst detected

  generator : ¬ (u ≡ 0ₕ∙ 20)
  generator = TripleGenerator.nonzero detected

  unique : (v : coHomRed 20 ℤ/2 X) → ¬ (v ≡ 0ₕ∙ 20) → v ≡ u
  unique v p = TripleGenerator.unique v u p generator

  square : ¬ (SqRed⁺ 20 2 u ≡ 0ₕ∙ 22)
  square = snd detected
