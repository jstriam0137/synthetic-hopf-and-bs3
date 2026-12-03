{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CappedNativeBarHead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import HopfInvariantOne.Algebra.GradedAbelianTransport as Grade
import HopfInvariantOne.Algebra.MilnorBigraded as N
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Continuation.CappedNativeBarRow as Cap
import HopfInvariantOne.Continuation.RightCapAugmentation as Bottom

module At (range : G.Cutoffs) (j : ℕ) (β : N.N j 1 .fst) (k K w : ℕ)
  (split : k + j ≡ K) (small : w ≤ k) (large : w ≤ K) (X : Pointed₀) where
  private
    module B = Bar.In range using (B)
    module V = Word.At range 0 K w large X
    module R = Cap.At range j β 0 k K w split small large X
    module U = Bottom.At range j β
    H : ℕ → AbGroup ℓ-zero
    H d = coHomRedGr (suc d) ℤ/2 X
    χ = G.In.At.comparison range 1 j .fst .fst β
    cast = Grade.At.hom H
  module From (v : V.Values) where
    private module L = R.From v
    named : (b : j ≤ w) (z : B.B j 1 .fst) → L.values j b .fst z ≡
      cast (R.shift 0) .fst (v 0 (R.fits 0 b) .fst (U.empty .fst (χ .fst z)))
    named b z = cong (λ m → m b .fst z) (L.values-above 0)
      ∙ cong (λ x → cast (R.shift 0) .fst (v 0 (R.fits 0 b) .fst x)) (U.at-right-weight z)
    higher : (i : ℕ) (b : suc i + j ≤ w) (z : B.B (suc i + j) 1 .fst) →
      L.values (suc i + j) b .fst z ≡ AbGroupStr.0g (H (k + (suc i + j)) .snd)
    higher i b z = cong (λ m → m b .fst z) (L.values-above (suc i))
      ∙ cong (λ x → h .fst (a .fst x)) (U.above-right-weight i z)
      ∙ cong (h .fst) (IsGroupHom.pres1 (a .snd)) ∙ IsGroupHom.pres1 (h .snd)
      where
      h = cast (R.shift (suc i))
      a = v (suc i) (R.fits (suc i) b)
