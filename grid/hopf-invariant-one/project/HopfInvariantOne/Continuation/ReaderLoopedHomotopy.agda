{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderLoopedHomotopy where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Full
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.LoopedSphereFundamental as Sphere
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Rows
import HopfInvariantOne.Geometry.RestrictedBarHomotopyInduction as Htpy
import HopfInvariantOne.Continuation.ReaderLoopedTower as Tower
import HopfInvariantOne.Continuation.ReaderLoopedHead as Head

module At (b l w v : ℕ) (room : w ≤ b) (room' : v ≤ b + l) (fits : v ≤ w) (range : G.Cutoffs) (h : ℕ) where
  private
    n = (2 + h) + b
    m = (2 + h) + (b + l)
    X = S₊∙ (suc n)
    Y = S₊∙ (suc m)
    module S = Stages.Window b w room using (Tower)
    module T = Stages.Window (b + l) v room' using (Tower)
    module A = Full.Window b w room range using (module SphereTower)
    module B = Full.Window (b + l) v room' range using (module SphereTower)
    module M = Tower.Window b l w v room room' fits range using (Map; module Row; module Pair; pull-tail)
    module R = Rows.Window b w v room fits range using (module Row; module Pair; restrict-tail)
    module H = Htpy.Window b w v room fits range using (module At)

  module On (s : S.Tower (2 + h) X) (t : T.Tower (2 + h) Y) (o : Sphere.Oriented l n m)
    (map : M.Map (2 + h) s t (Sphere.Oriented.sphere-map o))
    (c : A.SphereTower.Comparison h s) (d : B.SphereTower.Comparison h t) where
    private
      f = Sphere.Oriented.sphere-map o
      module S₀ = A.SphereTower.Start h s (c .fst) using (first)
      module S₁ = A.SphereTower.Start.Kernel h s (c .fst) (c .snd .fst) using (second; law)
      module T₀ = B.SphereTower.Start h t (d .fst) using (first)
      module T₁ = B.SphereTower.Start.Kernel h t (d .fst) (d .snd .fst) using (second; law)
      first = R.Row.Change.restrict (s .fst) 0 S₀.first
      second = R.Row.Change.restrict (s .snd .fst) 1 S₁.second
      pulled-first = M.Row.From.values s t f map 0 T₀.first
      pulled-second = M.Row.From.values (s .snd) (t .snd) (map .fst) (map .snd .snd) 1 T₁.second
      left = R.Pair.Restrict.square h s 0 S₀.first S₁.second S₁.law
      right = M.Pair.chain h s t f map 0 T₀.first T₁.second T₁.law
      tail = R.restrict-tail h s 0 S₀.first S₁.second (c .snd .snd)
      pulled-tail = M.pull-tail h s t f map 0 T₀.first T₁.second (d .snd .snd)
      module Comparison = H.At.Maps h s first pulled-first second pulled-second tail pulled-tail left right using (module H; module Under)
      module Start = Head.At.On.With b l w v room room' fits range h s t o map (c .fst) (d .fst) using (agrees)
    open Comparison.Under Start.agrees public using (Homotopy; choose)
    initial : Homotopy → R.Row.In.Values (s .snd .fst) 0
    initial δ = Comparison.H.With.values Start.agrees (δ .fst)
