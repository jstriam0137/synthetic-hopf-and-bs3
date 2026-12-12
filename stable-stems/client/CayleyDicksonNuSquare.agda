{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CayleyDicksonNuSquare where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
import StableStems.QuaternionicSquare as Mark
open import CayleyDicksonPointedProjection using (projection-pointed)
import ConventionalSquare as Conventional

private
  module F = Conventional.For (fst (suspMap 6 projection-pointed))
  module Result = F.Read Mark.sixth-class Mark.three-suspensions

-- For ν : S⁸ → S⁵ the map is (Σ³ν) ∘ (Σ⁶ν) : S¹⁴ → S⁸.
ν² : S₊∙ 14 →∙ S₊∙ 8
ν² = F.composite

agrees-with-self-join : Mark.sixth-class ≡ ST.∣ ν² ∣₂
agrees-with-self-join = Result.agrees

twice-ν² : pos 2 ℤ[ Stem.G 6 0 ]· ST.∣ ν² ∣₂ ≡ GroupStr.1g (snd (Stem.G 6 0))
twice-ν² = Result.doubles Mark.twice-sixth
