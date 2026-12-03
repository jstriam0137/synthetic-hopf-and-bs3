{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RestrictedBarHomotopyInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_; Σ-syntax)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Chain
import HopfInvariantOne.Geometry.RestrictedForwardAugmentedHomotopy as Head
import HopfInvariantOne.Geometry.RestrictedForwardHomotopyTail as Tail

module Window (base w v : ℕ) (room : w ≤ base) (fits : v ≤ w) (range : G.Cutoffs) where
  private
    module T = Stages.Window base w room using (Tower)
    module B = Chain.Window base w v room fits range using (module Row; module Pair; Tail)
    module R (r : ℕ) = Bar.In range r using (differential)
  module At (h : ℕ) (t : T.Tower (2 + h) (S₊∙ (Build.Window.a base w room (2 + h)))) where
    private
      module F = B.Row (t .fst) using (module In)
      module V = B.Row (t .snd .fst) using (module In)
      module A = Head.Window.At base w v room fits range h t using (Kernels; choose; module From)
      module R' = Tail.Window base w v room fits range using (Tail; extend; module Pair)
    module Maps (f₀ g₀ : F.In.Values 0) (f g : V.In.Values 1)
      (ff : B.Tail h t 0 f₀ f) (gg : B.Tail h t 0 g₀ g)
      (left : B.Pair.From.Law h t 0 f₀ f) (right : B.Pair.From.Law h t 0 g₀ g) where
      module H = A.From f₀ g₀ using (Agrees; module With)
      module Under (same : H.Agrees) where
        Homotopy = Σ[ κ ∈ A.Kernels ] R'.Tail h t 0 f₀ g₀ f g ff gg (H.With.values same κ)
        choose : PT.∥ Homotopy ∥₁
        choose = PT.rec PT.squash₁ make A.choose
          where
          module K (κ : A.Kernels) = H.With same κ using (values; identity)
          previous : (κ : A.Kernels) → R'.Pair.Data.Boundaries h t 0 f₀ g₀ (K.values κ)
          previous κ r ok x = K.identity κ r ok (R.differential r 0 .fst x)
          make : A.Kernels → PT.∥ Homotopy ∥₁
          make κ = PT.map (κ ,_) (R'.extend h t 0 f₀ g₀ f g ff gg (K.values κ) left right (previous κ))
