{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalDyadicInjectiveSource where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInjective)
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as H
import HopfInvariantOne.Algebra.MilnorCoassociativity as Align
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.CubicFrobenius as P
import HopfInvariantOne.Algebra.InjectiveReaderRegrading as Change
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Source
import HopfInvariantOne.Geometry.DyadicInjectiveGeneratorRead as Name
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteFirstMilnorRead as First
import HopfInvariantOne.Geometry.FiniteFirstMilnorReadInjection as FirstInj
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.SixForwardBarRows as Bar
import HopfInvariantOne.Comparison.Homology as Page

module Window (b w : ℕ) (room : w ≤ suc b) (tail : Source.Window.Continuation b w room) where
  private
    tower : Stages.Window.Tower (suc b) w room 6 (S₊∙ (Build.Window.a (suc b) w room 6))
    tower = Sphere.Window.At.first (suc b) w room 5 , tail
    module T = Real.SixLayerRealization (Six.Window.Selected.actual (suc b) w room tower) using (earlyTower)
    module W (d : ℕ) = Shift.Window T.earlyTower d using (source)
    page : ℕ → AbGroup ℓ-zero
    page d = Page.Construction.Homology (W.source d)
  module Selected = Bar.Window.On.Comparison b w room G.canonical tower using (Comparison; comparison)
  module From (choice : Selected.Comparison) (j : ℕ) (ok : P.twoPower j ≤ w) where
    private
      q = MP.twoPower j
      eq = Align.twoPower-agrees j
      bound : q ≤ w
      bound = subst (_≤ w) (sym eq) ok
      align = cong (λ z → 2 + (b + z)) eq
      module S = Source.Window.In.Actual b w room j ok tail using (E₂; generator)
      module R = First.Window.On.Chosen b w room G.canonical tower choice using (read)
      module I = FirstInj.Window.On.Chosen b w room G.canonical tower choice using (injective)
      module D = Change.Source page (H.H.Homology j) using (Moves; injective)
    read : AbGroupHom S.E₂ (H.H.Homology j)
    read = subst D.Moves align (R.read q bound)
    injective : isInjective read
    injective = D.injective align (R.read q bound) (I.injective q bound)
    named : read .fst S.generator ≡ H.class j
    named = Name.At.From.reads b w room j ok tail read injective
