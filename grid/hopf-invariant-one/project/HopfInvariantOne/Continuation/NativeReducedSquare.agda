{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeReducedSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.SmashProduct.Base using (_⋀_)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedComp)
import HopfInvariantOne.Continuation.NativeProductTransport as Transport
import HopfInvariantOne.Serre.RelativeProductAdjointComparison as Join
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Down
import HopfInvariantOne.Geometry.StrictStaircaseLengthTwoCorner as Corner
import HopfInvariantOne.Geometry.NativeSuspendedJoinNull as Native
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber

module At (X Y : ℕ → Pointed₀) (f : (i : ℕ) → X (suc i) →∙ X i)
  (g : (j : ℕ) → Y (suc j) →∙ Y j) (i j : ℕ) where
  private
    grid = Grid.smashGrid X Y f g
    X₂ = X (suc (suc i))
    Y₂ = Y (suc (suc j))
    ff = f i ∘∙ f (suc i)
    gg = g j ∘∙ g (suc j)
    module J = Join.Construction X₂ Y₂ (ff .fst) (gg .fst) using (actual)
    module N = Native.At X Y f g i j using (actual; module Relative)
    module V = Corner.At X Y f g i j using (module N; middle; top; corner)
  C : ℕ → Pointed₀
  C n = Stair.Construction.Stair grid n i j
  d : (n : ℕ) → C (suc n) →∙ C n
  d n = Down.Construction.step grid n i j
  module Along {Z₁ Z₃ Z₅ : Pointed₀} (low : Z₃ →∙ Z₁) (high : Z₅ →∙ Z₃)
    (z₀ : C 0 →∙ Z₁) (z₂ : C 2 →∙ Z₃) (z₄ : C 4 →∙ Z₅)
    (lower : z₀ ∘∙ (d 0 ∘∙ d 1) ≡ low ∘∙ z₂)
    (upper : z₂ ∘∙ (d 2 ∘∙ d 3) ≡ high ∘∙ z₄) where
    middle : V.N.P →∙ Z₃
    middle = z₂ ∘∙ V.middle
    top : V.N.Kar →∙ Z₅
    top = z₄ ∘∙ V.top
    corner : middle ∘∙ V.N.k ≡ high ∘∙ top
    corner = Transport.upper (d 2 ∘∙ d 3) high z₄ z₂ upper V.N.k V.middle V.top V.corner
    module L = Transport.Lower (d 0 ∘∙ d 1) low z₂ z₀ lower
      N.Relative.pointed-lift V.middle J.actual N.Relative.lift-square
      using (map; triangle)
