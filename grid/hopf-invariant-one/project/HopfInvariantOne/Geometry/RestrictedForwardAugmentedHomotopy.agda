{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RestrictedForwardAugmentedHomotopy where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Chain
import HopfInvariantOne.Geometry.FiniteAdamsStageResolution as Exact
import HopfInvariantOne.Geometry.FiniteBarGeometricAugmentation as Aug
import HopfInvariantOne.Geometry.FiniteAdamsAugmentationSplitting as Split
import HopfInvariantOne.Geometry.BarHeadHomotopySquare as Square
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.ReducedModTwoExponent as F₂
import HopfInvariantOne.Algebra.BoundedComparisonGeneratorLift as Lift

module Window (base w cutoff : ℕ) (room : w ≤ base) (fits : cutoff ≤ w) (range : G.Cutoffs) where
  private
    module T = Stages.Window base w room using (Tower; module Layer)
    module C = Chain.Window base w cutoff room fits range using (module Row)
    module P (r : ℕ) = Bar.In range r using (B; free-leading; unit-leading)
  module At (h : ℕ) (t : T.Tower (2 + h) (S₊∙ (Build.Window.a base w room (2 + h)))) where
    private
      module U = C.Row (t .fst) using (k; Z; ample; module In)
      module V = C.Row (t .snd .fst) using (k; Z; ample; module In)
      module I = T.Layer (t .fst) using (module S)
      module M = T.Layer (t .snd .fst) using (module S)
      module D (r : ℕ) = Geo.Differential M.S.projection I.S.projection ℤ/2 (suc (V.k + r)) using (differential)
      module E (r : ℕ) (ok : r ≤ cutoff) = Exact.Window.Row base w room (t .fst) r (≤-trans ok fits) using (module E)
      module S (r : ℕ) (ok : r ≤ cutoff) = Split.Window.At.Kernel base w room h t r (≤-trans ok fits) using (Splitting)
      module H = Aug.Window.At base w room h t range using (TopSection; choose-top)
      module WithHead (σ : H.TopSection) = Aug.Window.At.With base w room h t range σ using (choose-kernels)
    Kernels = (r : ℕ) (ok : r ≤ cutoff) → S.Splitting r ok
    choose : PT.∥ Kernels ∥₁
    choose = PT.rec PT.squash₁ (λ σ → PT.map (λ z r ok → z r (≤-trans ok fits)) (WithHead.choose-kernels σ)) H.choose-top
    module From (f g : U.In.Values 0) where
      private
        module F (r : ℕ) (ok : r ≤ cutoff) = U.In.In 0 f r ok using (extension)
        module Gg (r : ℕ) (ok : r ≤ cutoff) = U.In.In 0 g r ok using (extension)
        H₀ H₁ Hsphere : ℕ → AbGroup ℓ-zero
        H₀ r = coHomRedGr (suc (U.k + r)) ℤ/2 U.Z
        H₁ r = coHomRedGr (suc (V.k + r)) ℤ/2 V.Z
        Hsphere r = coHomRedGr (suc (U.k + r)) ℤ/2 (S₊∙ (Build.Window.a base w room (2 + h)))
      Agrees = (r : ℕ) (ok : r ≤ cutoff) (z : P.free-leading r 0 .fst) →
        E.E.quotient-pullback r ok .fst (F.extension r ok .fst z) ≡ E.E.quotient-pullback r ok .fst (Gg.extension r ok .fst z)
      module With (same : Agrees) (κ : Kernels) where
        private
          module In (r : ℕ) (ok : r ≤ cutoff) where
            δ : AbGroupHom (H₁ r) (H₀ r)
            δ = D.differential r
            ε : AbGroupHom (H₀ r) (Hsphere r)
            ε = E.E.quotient-pullback r ok
            m : AbGroupHom (P.free-leading r 0) (H₀ r)
            m = addGroupHom (P.free-leading r 0) (H₀ r) (F.extension r ok) (Gg.extension r ok)
            Y = S₊∙ (Build.Window.a base w room (2 + h))
            module A = AbGroupStr (coHomRedGr (suc (U.k + r)) ℤ/2 Y .snd)
            closed : (x : P.free-leading r 0 .fst) → ε .fst (m .fst x) ≡ A.0g
            closed x = IsGroupHom.pres· (ε .snd) _ _ ∙ cong (λ v → v A.+ ε .fst (Gg.extension r ok .fst x)) (same r ok x)
              ∙ F₂.doubles (suc (U.k + r)) Y _
            module Lifted = Lift.Into.Using.Closed δ ε (κ r ok .fst) (κ r ok .snd) m closed using (preimage; boundary)
        values : V.In.Values 0
        values r ok = compGroupHom (P.unit-leading r 0) (In.Lifted.preimage r ok)
        private module Z (r : ℕ) (ok : r ≤ cutoff) = V.In.In 0 values r ok using (extension; on-unit)
        private module Full = Square.At.From range 0 V.k cutoff V.ample U.ample M.S.projection I.S.projection values f g using (OnGenerators; complete)
        identity : (r : ℕ) (ok : r ≤ cutoff) (z : P.free-leading r 0 .fst) →
          D.differential r .fst (Z.extension r ok .fst z) ≡ In.m r ok .fst z
        identity = Full.complete (λ r ok z → cong (D.differential r .fst) (Z.on-unit r ok z)
          ∙ In.Lifted.boundary r ok (P.unit-leading r 0 .fst z))
