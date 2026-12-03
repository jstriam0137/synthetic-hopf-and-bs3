{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalDiagonalCriterion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumLeft; zero-≤; suc-≤-suc)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Continuation.FirstMixedWindow as Bounds
import HopfInvariantOne.Continuation.AssembleDiagonalDegrees as Assemble
import HopfInvariantOne.Continuation.ProductVerticalConvolution as Vertical
import HopfInvariantOne.Continuation.BoundedWindowLayerExact as Consequences
import HopfInvariantOne.Continuation.CanonicalStaircaseConnectivity as Low
import HopfInvariantOne.Continuation.SmashStaircaseCohomology as Stair
import HopfInvariantOne.Continuation.CanonicalDiagonalOverlaps as Common

module At (b c w : ℕ) (fits : w ≤ b) (fits′ : w ≤ c)
  (s : Canonical.Factor.Continuation b w fits) (t : Canonical.Factor.Continuation c w fits′) where
  private
    module F = Canonical.Factor.On b w fits s using (X; step)
    module G = Canonical.Factor.On c w fits′ t using (X; step)
    module R = Bounds.Range b c w fits using (u; room; module B)
    module V = Vertical.At b c R.u w fits fits′ R.room s t using (C; d; base; module L)
    module E = Consequences.At R.u w R.room V.C V.d using (Ghosts; augmentation; higher)
    module D (d : ℕ) = Stair.At F.X G.X F.step G.step d using (kills; Faces)
    module L = Low.At b c w fits fits′ s t using (low)
    module O = Common.At b c w fits fits′ s t using (overlaps)
  Faces = (n i j d r : ℕ) → r ≤ w → n + (i + j) ≤ 5 →
    suc d + (n + (i + j)) ≡ (7 + b) + ((7 + c) + r) → D.Faces d n i j

  module From (faces : Faces) where
    abstract
      ghosts : E.Ghosts
      ghosts = Assemble.At.all b c w fits (λ n d → Kills (V.d n) d)
        (λ d le → Exact.Exact.surjective-quotient-zero-restriction (V.d 0) ℤ/2 d (V.base d le))
        (λ n d → L.low n 0 0 d)
        (λ n d r within depth grade → D.kills d n 0 0
          (faces n 0 0 d r within depth grade)
          (O.overlaps n 0 0 d r within depth grade))

      augmentation : V.L.E.W.AugmentationExact
      augmentation = E.augmentation ghosts

      higher : V.L.E.W.HigherExact
      higher = E.higher ghosts
