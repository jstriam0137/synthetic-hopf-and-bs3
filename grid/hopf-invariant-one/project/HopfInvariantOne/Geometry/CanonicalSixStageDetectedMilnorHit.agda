{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalSixStageDetectedMilnorHit where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CanonicalSixStageMilnorSource as Source
import HopfInvariantOne.Geometry.CanonicalMilnorHitComparison as Checked
import HopfInvariantOne.Geometry.DegreeSixteenCofiberPrimitiveRead as Read
import HopfInvariantOne.Geometry.FiniteJoinCutoffSeventeen as Cutoff
import HopfInvariantOne.Algebra.WangCobarTargets as Targets

open Checked using (Continuation; presentation) public
module Actual (tail : Continuation) where
  private module S = Source.Actual tail using (shifted)
  open Checked.Actual tail S.shifted public using (Detection; h₄)
  private
    module Q = Source.Actual.Q tail using (geometric-d₂)
    module TH = Source.Actual.Q.Differential.TH tail using (module Hg)
  detected : HSpace (S₊∙ 7) → PT.∥ Detection ∥₁
  detected hs = PT.rec PT.squash₁ (λ result → Checked.Actual.With.exists tail S.shifted result Read.reading) (Cutoff.finite-base hs)
  nonzero : HSpace (S₊∙ 7) → Q.geometric-d₂ .fst h₄ ≡ TH.Hg.0g → ⊥
  nonzero hs p = PT.rec isProp⊥ (λ { (t , e) → Targets.At.target-nonzero 0 (sym e ∙ cong (t .fst) p ∙ IsGroupHom.pres1 (t .snd)) }) (detected hs)
