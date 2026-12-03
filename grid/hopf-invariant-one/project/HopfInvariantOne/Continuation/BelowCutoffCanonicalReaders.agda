{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BelowCutoffCanonicalReaders where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (idfun∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality as Natural
import HopfInvariantOne.Continuation.BelowCutoffCanonicalPageMaps as Actual
import HopfInvariantOne.Geometry.CanonicalCutoffOverFirst as Cut
import HopfInvariantOne.Geometry.CanonicalCutoffBarRestriction as Restrict
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.FiniteFirstMilnorRead as First
import HopfInvariantOne.Geometry.FiniteThirdMilnorRead as Third
import HopfInvariantOne.Continuation.BelowCutoffOrdinaryReaders as Read
import HopfInvariantOne.Continuation.BelowCutoffTowerRead as Tower

-- Use the very same fixed six-square comparison as secondary naturality.
module At (b w v : ℕ) (room : w ≤ suc b) (fits : v ≤ w) (range : G.Cutoffs) where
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
      module A = Rows.Window.On b w room range W using (module Comparison)
      module B = Rows.Window.On b v small range V using (module Comparison)
      module Ψ = Restrict.At.On.With (suc b) w v room fits range wide narrow fixed using (map)
      module Upper (n : ℕ) = C.Given.R.On.Early wide narrow (fixed .fst) n using (sourceHomologyMap; targetHomologyMap)
      module Maps = Actual.At.On b w v room fits range wide narrow fixed using (first; third)
    module From (choice : A.Comparison.Comparison) (choice′ : B.Comparison.Comparison) where
      private
        module F = First.Window.On.Chosen b w room range W choice using (read)
        module F′ = First.Window.On.Chosen b v small range V choice′ using (read)
        module Q = Third.Window.On.Chosen b w room range W choice using (read)
        module Q′ = Third.Window.On.Chosen b v small range V choice′ using (read)
        module R = Read.Window.At.From b w v room fits range W V Ψ.map choice choice′ using (module Grade)
      module Grade (t : ℕ) (ok : t ≤ v) where
        private big = ≤-trans ok fits
        abstract
          first : F.read t big ≡ compGroupHom (Upper.sourceHomologyMap ((2 + b) + t)) (F′.read t ok)
          first = R.Grade.first t ok ∙ cong (λ z → compGroupHom z (F′.read t ok))
            (Maps.first t)
          third : Q.read t big ≡ compGroupHom (Upper.targetHomologyMap (suc b + t)) (Q′.read t ok)
          third = R.Grade.third t ok ∙ cong (λ z → compGroupHom z (Q′.read t ok))
            (Maps.third t)
