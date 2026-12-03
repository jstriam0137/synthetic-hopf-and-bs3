{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalMilnorHitComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CanonicalSixStageShiftedArrow as Source
import HopfInvariantOne.Geometry.CanonicalCutoffDetectedSquare as Square
import HopfInvariantOne.Geometry.CutoffSeventeenShiftedMilnorHit as Named
import HopfInvariantOne.Geometry.DegreeSixteenCofiberReadType as Read
import HopfInvariantOne.Geometry.Degree17BaseAtCutoff as Base
import HopfInvariantOne.Algebra.MilnorDetectedSecondarySquare as Hit
import HopfInvariantOne.Algebra.WangBigradedOperations as O
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as H

open Source using (Continuation; presentation) public
module Actual (tail : Continuation) (coordinate : AbGroupEquiv (Source.Actual.SH.Homology tail) (O.At.Source 0)) where
  private
    module Q = Source.Actual.Q tail using (geometric-d₂)
    module SH = Source.Actual.SH tail using (Homology)
    module TH = Source.Actual.TH tail using (Homology)
  h₄ : SH.Homology .fst
  h₄ = invEq (coordinate .fst) (H.class 4)
  Detection = Σ[ t ∈ AbGroupHom TH.Homology (O.At.Target 0) ] t .fst (Q.geometric-d₂ .fst h₄) ≡ O.At.expected 0
  module With (result : Base.Result) (v : Read.Reading) where
    private
      r = result .fst
      s = result .snd .fst
      one = result .snd .snd .fst .fst
      module R = Square.At tail r s one using (Square; module From)
      module N = Named.Actual result using (source; target; h₄; source-generator; value)
      module NS = Named.Actual.Shifted result using (geometric-d₂)
      module NSH = Named.Actual.Shifted.Differential.SH result using (Homology)
      module NTH = Named.Actual.Shifted.Differential.TH result using (Homology)
    module On (m : R.Square) where
      private
        module V = Hit.At {S = SH.Homology} {T = TH.Homology} {U = NSH.Homology} {V = NTH.Homology}
          Q.geometric-d₂ NS.geometric-d₂ coordinate N.source N.target N.h₄ N.source-generator N.value m using (observation; value)
      result-map : Detection
      result-map = V.observation , V.value
    exists : PT.∥ Detection ∥₁
    exists = PT.map On.result-map (R.From.exists v)
