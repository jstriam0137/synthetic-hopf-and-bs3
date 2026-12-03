{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricBarCompositeEndomorphism where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.GeometricHomotopyRows as Rows
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Chain
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as Reverse
import HopfInvariantOne.Geometry.FullGeometricBarExtensionLinearity as LinearU
import HopfInvariantOne.Geometry.BoundedGeometricCoefficientAction as Act
import HopfInvariantOne.Geometry.ForwardPublicCoefficientLinearity as LinearB
import HopfInvariantOne.Geometry.NativeGradedBarEvaluation as Native
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ReverseGeometricBarChainSquare as BackSquare

module Window (base w : ℕ) (room : w ≤ base) (range : G.Cutoffs) where
  private
    module T = Stages.Window base w room using (Layer; Tower)
    module F = Chain.Window base w room range using (module Row; module Pair)
  module R = Rows.Window base w room using (module O; module Layer; module Pair)
  module O = R.O using (Row; module Row; Map; module Map; then; sum; id)
  module BarRow (s : ℕ) where
    private module N = Native.At range s using (Y; module In)
    row : O.Row
    O.Row.Gr row = N.Y
    O.Row.act row g e _ = N.In.action g e
  module Layer {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) (s : ℕ) where
    private
      module B = F.Row layer using (k; ample; Z; module In)
      module U = Reverse.Window.Row base w room layer range s using (Values)
      module M = R.Layer layer using (row; module A)
    Forward = B.In.Values s
    Backward = U.Values
    module By (b : Forward) (u : Backward) where
      private
        module X = LinearU.Window.Row.From base w room layer range s u using (map; module In)
        module Y = LinearB.At.By range s B.k w B.ample B.Z b using (map; module On)
      reverse : O.Map M.row (BarRow.row s)
      O.Map.at reverse = X.map
      O.Map.linear reverse = X.In.linear
      forward : O.Map (BarRow.row s) M.row
      O.Map.at forward = Y.map
      O.Map.linear forward g e i j a x = Y.On.linear g i x e j a ∙ cong
        (λ p → Act.At.In.act B.Z B.k w p g e j a .fst (Y.map g i .fst x)) (isProp≤ B.ample M.A.ample)
      c : O.Map M.row M.row
      c = O.sum (O.then reverse forward) O.id
  module Adjacent (h : ℕ) {X : Pointed₀} (t : T.Tower (2 + h) X) (s : ℕ) where
    private
      module L = Layer (t .fst) s using (Forward; Backward; module By)
      module H = Layer (t .snd .fst) (suc s) using (Forward; Backward; module By)
      module P = R.Pair {h = h} {X = X} t using (d; module First; module Next)
    module With (b₀ : L.Forward) (b₁ : H.Forward) (u₀ : L.Backward) (u₁ : H.Backward)
      (forward : F.Pair.From.Law h t s b₀ b₁)
      (reverse : BackSquare.Window.Pair.From.Law base w room range h t s u₀ u₁) where
      private
        module Low = L.By b₀ u₀ using (forward; reverse; c)
        module High = H.By b₁ u₁ using (forward; reverse; c)
      abstract
        commutes : (r : ℕ) (b : r ≤ w) (x : O.Row.Gr P.Next.row r .fst) →
          O.Map.at P.d r b .fst (O.Map.at High.c r b .fst x) ≡ O.Map.at Low.c r b .fst (O.Map.at P.d r b .fst x)
        commutes r b x = IsGroupHom.pres· (O.Map.at P.d r b .snd) _ _
          ∙ cong (λ y → AbGroupStr._+_ (O.Row.Gr P.First.row r .snd) y (O.Map.at P.d r b .fst x))
            (forward r b (O.Map.at High.reverse r b .fst x) ∙ cong (O.Map.at Low.forward r b .fst) (reverse r b x))
