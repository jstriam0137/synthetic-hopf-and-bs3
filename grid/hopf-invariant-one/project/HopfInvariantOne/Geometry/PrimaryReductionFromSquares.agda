{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.PrimaryReductionFromSquares where

-- The actual sphere H-space, Hopf attachment, Thom generator and imported
-- synthetic squares now feed the elementary primary argument. Only the
-- conventional Adem identities remain as inputs here. Sq^0=id has been
-- proved for these actual operations in all degrees.
-- This conditional primary restriction is not the final classification.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (≤-refl; <-weaken)
open import Cubical.Data.Nat.Order.Inductive using (_<ᵗ_; <ᵗ→<)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import HopfInvariantOne.Geometry.HSpaceCoherence
  using (RawHSpace; forget-unit-coherence)
import HopfInvariantOne.Geometry.SphereHSpaceMod2 as Hopf
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
import HopfInvariantOne.Algebra.PrimaryAdem as Primary
open import HopfInvariantOne.Algebra.PrimaryArithmetic using (PowerOfTwo)

module FromRaw (n : ℕ) (h : RawHSpace (S₊∙ (suc n))) where
  module Geometric = Hopf.FromRaw n h
  module Cohomology = Total.Construction Geometric.attachment

  degree-is-power : Cohomology.RemainingLaws → PowerOfTwo (2 + n)
  degree-is-power laws =
    P.top-square-degree-is-power (suc n)
      (Cohomology.ι Geometric.degree Geometric.lower)
      (Cohomology.Sq-reflects-nonzero Geometric.degree Geometric.degree
        ≤-refl Geometric.lower (Geometric.top-square-nonzero ≤-refl))
      (λ i positive below →
        Cohomology.Sq-lifts-zero Geometric.degree i
          (<-weaken (<ᵗ→< below)) Geometric.lower
          (Geometric.intermediate-square-zero i (<ᵗ→< positive) (<ᵗ→< below)
            (<-weaken (<ᵗ→< below))))
    where
    module P = Primary.Primary Cohomology.total (Cohomology.action laws)

module FromHSpace (n : ℕ) (h : HSpace (S₊∙ (suc n))) where
  open FromRaw n (forget-unit-coherence h) public
