{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BelowCutoffCanonicalPageMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (idfun∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Continuation.BelowCutoffWindowMaps as Align
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Geometry.CanonicalCutoffOverFirst as Cut
import HopfInvariantOne.Geometry.CanonicalCutoffBarRestriction as Restrict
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
      module Ψ = Restrict.At.On.With (suc b) w v room fits range wide narrow fixed using (map)
      module Upper (n : ℕ) = C.Given.R.On.Early wide narrow (fixed .fst) n using (sourceHomologyMap; targetHomologyMap)
      module Actual = Align.At (Six.Window.Selected.actual (suc b) w room {X = S.X} W)
        (Six.Window.Selected.actual (suc b) v small {X = T.X} V) (idfun∙ S.X) (fixed .fst) using (source; target)
      module K = Tower.Window (suc b) w v room fits range using (module At)
      module WL = Stages.Window (suc b) w room using (module Layer)
      module VL = Stages.Window (suc b) v small using (module Layer)
      X₁ = WL.Layer.S.next {h = 5} {X = S.X} (W .fst)
      Y₁ = VL.Layer.S.next {h = 5} {X = T.X} (V .fst)
      X₂ = WL.Layer.S.next {h = 4} {X = X₁} (W .snd .fst)
      Y₂ = VL.Layer.S.next {h = 4} {X = Y₁} (V .snd .fst)
      module I = K.At 2 0 {X = S.X} {Y = T.X} W V (idfun∙ S.X) Ψ.map using (map)
      module O = K.At 0 2 {X = X₂} {Y = Y₂} (W .snd .snd) (V .snd .snd) (Ψ.map .snd .snd .fst)
        (Ψ.map .snd .snd .snd .snd) using (map)
    abstract
      first : (t : ℕ) → H.Induced.onHomologyHom (I.map ((2 + suc b) + t)) ≡ Upper.sourceHomologyMap ((2 + b) + t)
      first t = Actual.source ((2 + b) + t)
      third : (t : ℕ) → H.Induced.onHomologyHom (O.map (suc b + t)) ≡ Upper.targetHomologyMap (suc b + t)
      third t = Actual.target (suc b + t)
