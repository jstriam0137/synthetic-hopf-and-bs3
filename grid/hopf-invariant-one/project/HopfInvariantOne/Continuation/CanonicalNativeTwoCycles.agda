{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalNativeTwoCycles where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Selected
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Continuation.CanonicalDiagonalWindow as Exact
import HopfInvariantOne.Continuation.ProductSphereWindow as Bare
import HopfInvariantOne.Continuation.ProductNativeWindow as Grid
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Product
import HopfInvariantOne.Continuation.MappedStaircaseCorner as Map
import HopfInvariantOne.Continuation.NativeTwoCycleRepresentatives as Cycles

module At (b c w : ℕ) (fits : w ≤ b) (fits′ : w ≤ c)
  (s : Canonical.Factor.Continuation b w fits) (t : Canonical.Factor.Continuation c w fits′) where
  private
    module F = Canonical.Factor.On b w fits s using (X; step)
    module G = Canonical.Factor.On c w fits′ t using (X; step)
    module P = Product.At b c w fits fits′ using (u; room; module Into)
    module V = Grid.At b c P.u w fits fits′ P.room s t using (prior; module Into)
    module S = Bare.At.Factors b c w fits fits′ s t using (orientation)
    module E = Exact.At b c w fits fits′ s t using (augmentation; higher)
    module L₀ = Selected.Window.Selected b w fits (Sphere.Window.At.first b w fits 5 , s) using (actual)
    module R₀ = Selected.Window.Selected c w fits′ (Sphere.Window.At.first c w fits′ 5 , t) using (actual)
    module L = Real.SixLayerRealization L₀.actual using (firstFive)
    module R = Real.SixLayerRealization R₀.actual using (firstFive)
    module K = Map.At F.X (λ j → G.X (suc j)) F.step (λ j → G.step (suc j)) 1 0 using (module To)
  module Target (v : Selected.Window.SphereTower P.u w P.room) where
    private
      module N = V.Into v S.orientation E.augmentation E.higher using (realization)
      module U = EM.Realization N.realization using (tower)
      module M = P.Into s t v using (OrientedExtension; extension; induced; degree₃; degree₄)
    open M public using (OrientedExtension; extension)
    module Along (e : OrientedExtension) where
      private module C = K.To.Corner {p = V.prior} U.tower (M.induced e) using (middle; top; corner; module L)
      module Degrees (a b′ : ℕ) where
        module Result = Cycles.At.Along L.firstFive R.firstFive N.realization a b′ M.degree₃ M.degree₄
          C.middle C.top C.corner C.L.map C.L.triangle using (module Cycles)
