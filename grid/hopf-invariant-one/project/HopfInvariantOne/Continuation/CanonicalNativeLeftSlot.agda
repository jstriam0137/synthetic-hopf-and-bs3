{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalNativeLeftSlot where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedComp)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Realization; EMCoordinates)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (module StageConnectivity)
open import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality using (stage-homogeneous)
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Selected
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Continuation.CanonicalDiagonalWindow as Exact
import HopfInvariantOne.Continuation.ProductSphereWindow as Bare
import HopfInvariantOne.Continuation.ProductNativeWindow as Grid
import HopfInvariantOne.Continuation.ProductVerticalConvolution as Vertical
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Product
import HopfInvariantOne.Continuation.MappedStaircaseCorner as Map
import HopfInvariantOne.Continuation.NativeCartesianLeftRead as Read

private
  module Positive {Z : Pointed₀} {L₀ L₁ L₂ L₃ L₄ : EMCoordinates}
    (t : Realization Z L₀ L₁ L₂ L₃ L₄)
    (b₃ : (i : Fin (EMCoordinates.count L₃)) → 3 ≤ EMCoordinates.degree L₃ i)
    (b₄ : (i : Fin (EMCoordinates.count L₄)) → 3 ≤ EMCoordinates.degree L₄ i) where
    private module U = Realization t
    homogeneous : isHomogeneous (fiber∙ U.S₃.projection)
    homogeneous = stage-homogeneous {X = U.X₃} {L = L₃} U.observations₃
    connected : isConnected 3 (typ (fiber∙ (U.S₃.projection ∘∙ U.S₄.projection)))
    connected = isConnectedComp (U.S₃.projection .fst) (U.S₄.projection .fst) 3
      (StageConnectivity.projection-connected {X = U.X₃} {L = L₃} U.observations₃ 3 b₃)
      (StageConnectivity.projection-connected {X = U.X₄} {L = L₄} U.observations₄ 3 b₄) (pt U.X₃)

module At (b c w : ℕ) (fits : w ≤ b) (fits′ : w ≤ c)
  (s : Canonical.Factor.Continuation b w fits) (t : Canonical.Factor.Continuation c w fits′) where
  private
    module F = Canonical.Factor.On b w fits s using (X; step)
    module G = Canonical.Factor.On c w fits′ t using (X; step)
    module P = Product.At b c w fits fits′ using (u; room; module Into)
    module V = Grid.At b c P.u w fits fits′ P.room s t using (prior; module Into)
    module C = Vertical.At b c P.u w fits fits′ P.room s t using (base; module L)
    module S = Bare.At.Factors b c w fits fits′ s t using (orientation)
    module E = Exact.At b c w fits fits′ s t using (augmentation; higher)
    module K = Map.At F.X (λ j → G.X (suc j)) F.step (λ j → G.step (suc j)) 1 0 using (module To)
  module Target (v : Selected.Window.SphereTower P.u w P.room) where
    private
      module T = Selected.Window.Selected P.u w P.room v using (actual)
      module N = V.Into v S.orientation E.augmentation E.higher using (realization)
      module U = Realization N.realization using (tower)
      module B = C.L.From C.base E.augmentation E.higher T.actual S.orientation using (module On)
      module M = P.Into s t v using (OrientedExtension; extension; induced; degree₃; degree₄)
      module H = Positive N.realization M.degree₃ M.degree₄
    open M public using (OrientedExtension; extension)
    module Along (e : OrientedExtension) where
      private
        module Global = TowerSixMap (B.On.Completed.late (e .fst) (e .snd .snd))
        module Corner = K.To.Corner {p = V.prior} U.tower (M.induced e)
      module Endpoint = Read.At.Into.Along F.X G.X F.step G.step U.tower Global.on₃ Global.on₄ (sym Global.square₃)
        Corner.top Corner.corner H.connected H.homogeneous
