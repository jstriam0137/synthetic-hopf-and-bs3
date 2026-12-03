{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricFourCompositeRows where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Native
import HopfInvariantOne.Geometry.SixForwardBarRows as B
import HopfInvariantOne.Geometry.FiniteReverseBarThroughThree as U
import HopfInvariantOne.Geometry.GeometricBarCompositeEndomorphism as Composite
import HopfInvariantOne.Geometry.GeometricCompositeHeadCycles as Head
import HopfInvariantOne.Geometry.FiniteBarHeadValues as Heads
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Forward

module Window (b w : ℕ) (room : w ≤ suc b) (range : G.Cutoffs) where
  private
    m = suc b
    module Base = Build.Window m w room using (a)
    module T = Stages.Window m w room using (Tower)
    module C = Composite.Window m w room range using (module R; module O; module Layer; module Adjacent)
  module On (t : T.Tower 6 (S₊∙ (Base.a 6))) where
    module Selected = B.Window.On b w room range t using (module Comparison; module Chosen)
    module Chosen (data-b : Selected.Comparison.Comparison) where
      private
        module V = Selected.Chosen data-b using (v0; v0-computes; v1; v2; v3; law0; law1; law2)
        module R = U.Window.At m w room range 2 t using (u₀; u₁; u₂; u₃; row₀; square₁; square₂; square₃)
      module M₀ = C.Layer.By (t .fst) 0 V.v0 R.u₀ using (c; forward; reverse)
      module M₁ = C.Layer.By (t .snd .fst) 1 V.v1 R.u₁ using (c; forward; reverse)
      module M₂ = C.Layer.By (t .snd .snd .fst) 2 V.v2 R.u₂ using (c; forward; reverse)
      module M₃ = C.Layer.By (t .snd .snd .snd .fst) 3 V.v3 R.u₃ using (c; forward; reverse)
      module Law₁ = C.Adjacent.With 4 t 0 V.v0 V.v1 R.u₀ R.u₁ V.law0 R.square₁ using (commutes)
      module Law₂ = C.Adjacent.With 3 (t .snd) 1 V.v1 V.v2 R.u₁ R.u₂ V.law1 R.square₂ using (commutes)
      module Law₃ = C.Adjacent.With 2 (t .snd .snd) 2 V.v2 V.v3 R.u₂ R.u₃ V.law2 R.square₃ using (commutes)
      private
        module H = Head.Window.At.Start m w room 4 t range (data-b .fst) using (module In)
        module Raw = Heads.Window.At.Chosen m w room 4 t range (data-b .fst) using (computes)
        module F = Forward.Window.Row.In m w room range (t .fst) 0 using (module In)
      abstract
        head : (r : ℕ) (i : r ≤ w) (z : H.In.H r i .fst) → C.O.Map.at M₀.c r i .fst z ≡ H.In.defect r i .fst z
        head r i z = cong (λ y → AbGroupStr._+_ (H.In.H r i .snd) y z)
          (cong (λ v → F.In.extension v r i .fst x) V.v0-computes ∙ Raw.computes r i x)
          where
          x : Native.In.free-leading range r 0 .fst
          x = R.row₀ r i .fst z
