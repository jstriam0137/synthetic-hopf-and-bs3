{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.FourthVanishing where

-- The inner bracket in the eleventh-stem shuffle lands in pi_24(S^20).
-- This is the fourth stable stem, at stage 14 of the existing range API.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; const∙)
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π')
open import StableStems.Range using (module Stem)
import StemSeven.FourthStem as Existing

Map : Type₀
Map = S₊∙ 24 →∙ S₊∙ 20

zero-map : Map
zero-map = const∙ (S₊∙ 24) (S₊∙ 20)

private module R = Stem 4

abstract
  -- The same transport as StableStems.Vanishing.fourth-stem 14,
  -- importing only the fourth-stem calculation and the stable range.
  contractible : isContr (π' 24 (S₊∙ 20))
  contractible = isOfHLevelRespectEquiv 0 (fst (R.stabilize 14))
    (isOfHLevelRespectEquiv 0 (invEquiv (fst (R.step 0))) Existing.fourth-stem)

  all-zero : (x : π' 24 (S₊∙ 20)) → x ≡ ST.∣ zero-map ∣₂
  all-zero x = sym (snd contractible x) ∙ snd contractible ST.∣ zero-map ∣₂

  class-zero : (f : Map) → ST.∣ f ∣₂ ≡ ST.∣ zero-map ∣₂
  class-zero f = all-zero ST.∣ f ∣₂

  -- Retain the truncation: class vanishing supplies a mere pointed
  -- nullhomotopy, with no choice of nullhomotopies asserted.
  null : (f : Map) → PT.∥ f ≡ zero-map ∥₁
  null f = Iso.fun ST.PathIdTrunc₀Iso (class-zero f)
