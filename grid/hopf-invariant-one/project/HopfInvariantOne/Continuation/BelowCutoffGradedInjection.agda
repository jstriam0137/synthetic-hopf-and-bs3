{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BelowCutoffGradedInjection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.Group.Morphisms using (isInjective; module IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.CanonicalCutoffOverFirst as Cut
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.FiniteFirstMilnorRead as First
import HopfInvariantOne.Geometry.FiniteFirstMilnorReadInjection as Inject
import HopfInvariantOne.Continuation.BelowCutoffCanonicalReaders as Read

module At (b w v : ℕ) (room : w ≤ suc b) (fits : v ≤ w) where
  private
    small = ≤-trans fits room
    module C = Cut.At (suc b) w v room fits using (Source; Target; module Given)
    module S = Sphere.Window.At (suc b) w room 5 using (X; first)
    module T = Sphere.Window.At (suc b) v small 5 using (X; first)
  module On (wide : C.Source) (narrow : C.Target) (fixed : C.Given.Fixed wide narrow) where
    private
      W : Stages.Window.Tower (suc b) w room 6 S.X
      W = S.first , wide
      V : Stages.Window.Tower (suc b) v small 6 T.X
      V = T.first , narrow
      module A = Rows.Window.On.Comparison b w room G.canonical W using (Comparison; comparison)
      module B = Rows.Window.On.Comparison b v small G.canonical V using (Comparison; comparison)
      module R = Read.At.On b w v room fits G.canonical wide narrow fixed using (module From)
    module Grade (t : ℕ) (ok : t ≤ v) where
      private
        big = ≤-trans ok fits
        module Upper = C.Given.R.On.Early wide narrow (fixed .fst) ((2 + b) + t) using (sourceHomologyMap)
        module Chosen (a : A.Comparison) (v′ : B.Comparison) where
          private
            module I = Inject.Window.On.Chosen b w room G.canonical W a using (injective)
            module V′ = First.Window.On.Chosen b v small G.canonical V v′ using (read)
            module E = R.From.Grade a v′ t ok using (first)
          reflects : isInjective Upper.sourceHomologyMap
          reflects x vanishes = I.injective t big x
            (cong (λ h → h .fst x) E.first ∙ cong (V′.read t ok .fst) vanishes ∙ IsGroupHom.pres1 (V′.read t ok .snd))
      abstract
        injective : isInjective Upper.sourceHomologyMap
        injective = PT.rec (isPropIsInjective Upper.sourceHomologyMap)
          (λ a → PT.rec (isPropIsInjective Upper.sourceHomologyMap) (Chosen.reflects a) B.comparison) A.comparison
