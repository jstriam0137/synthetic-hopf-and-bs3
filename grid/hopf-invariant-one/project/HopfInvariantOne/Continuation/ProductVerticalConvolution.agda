{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductVerticalConvolution where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Down
import HopfInvariantOne.Geometry.SmashStaircase as Smash
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Bottom
import HopfInvariantOne.Geometry.BoundedConvolutionSixComparison as Comparison
import HopfInvariantOne.Geometry.ConvolutionSixLayerLift as Six
import HopfInvariantOne.Geometry.ConvolutionFiniteComparison as Five
import HopfInvariantOne.Geometry.FiniteAdamsStages as Target
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Selected
import HopfInvariantOne.Geometry.FiniteSphericalStaircaseSecondary as Native

module At (b c u w : ℕ) (r : w ≤ b) (q : w ≤ c) (room : w ≤ u)
  (x : Bottom.Factor.Continuation b w r) (y : Bottom.Factor.Continuation c w q) where
  private
    module F = Bottom.Factor.On b w r x using (X; step)
    module G = Bottom.Factor.On c w q y using (X; step)
    grid = Smash.smashGrid F.X G.X F.step G.step
    module S = Stair.Construction grid using (Stair; tail)
    module V = Down.Construction grid using (step; step-tail)
    module B = Comparison.Window u w room using (upper; descending; module Source)
    module T = Target.Window u w room using (Tower)
  C : ℕ → Pointed₀
  C n = S.Stair n 0 0
  d : (n : ℕ) → C (suc n) →∙ C n
  d n = V.step n 0 0
  module L = Six.At C d B.upper B.descending using (module E; module From)
  -- The proof uses the defining zero case of the vertical step only.
  base : L.E.W.BaseSurjective
  base k _ = Bottom.At.onto b c w r q x y k
  module On {Z : Pointed₀} (tower : T.Tower 6 Z) (φ : C 0 →∙ Z)
    (aug : L.E.W.AugmentationExact) (higher : L.E.W.HigherExact) where
    private
      module U = Selected.Window.Selected u w room tower using (actual)
      module Built = L.From base aug higher U.actual φ using (Whole)
    abstract
      choose : PT.∥ Built.Whole ∥₁
      choose = B.Source.Target.Exact.comparison C d tower φ base aug higher

  private
    module N = Native.At F.X G.X F.step G.step 1 0 using (source)
    module D = Five.At C d B.upper B.descending using (source)
    top = S.tail 0 0 0
    prior = d 0 ∘∙ top
  -- The ordinary five-arrow comparison for the left-index shift has the
  -- exact source type consumed by the spherical staircase secondary lift.
  left-window : TowerSixMap (N.source (C 0) prior) D.source
  left-window = record
    { on₀ = idfun∙ (C 0)
    ; on₁ = top ; on₂ = S.tail 1 0 0 ; on₃ = S.tail 2 0 0
    ; on₄ = S.tail 3 0 0 ; on₅ = S.tail 4 0 0
    ; square₀ = sym (∘∙-idʳ prior)
    ; square₁ = V.step-tail 0 0 0 ; square₂ = V.step-tail 1 0 0
    ; square₃ = V.step-tail 2 0 0 ; square₄ = V.step-tail 3 0 0 }
