{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ActualOperationFreeBar where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HopfInvariantOne.Algebra.FreeLeadingBarContraction as Leading
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationBarChains as Chain
import HopfInvariantOne.Geometry.ActualOperationBarDuality as Dual

module In (range : G.Cutoffs) (d : ℕ) where
  B : ℕ → AbGroup ℓ-zero
  B r = G.In.At.Bar range r d
  boundary : (r : ℕ) → AbGroupHom (B (suc r)) (B r)
  boundary r = Chain.At.boundary range r d
  private
    bit : (u : Scalars .fst) → AbGroupStr._+_ (Scalars .snd) u u ≡ AbGroupStr.0g (Scalars .snd)
    bit false = refl
    bit true = refl
    two : ∀ r (z : B r .fst) → AbGroupStr._+_ (B r .snd) z z ≡ AbGroupStr.0g (B r .snd)
    two r z = Dual.Points.separates range r d _ _ (λ f → IsGroupHom.pres· (f .snd) z z ∙ bit (f .fst z) ∙ sym (IsGroupHom.pres1 (f .snd)))
    first : ∀ z → boundary 0 .fst z ≡ AbGroupStr.0g (B 0 .snd)
    first z = refl
  -- A unit leading operation leaves r positive letters. A positive
  -- leading operation is the first of r+1 positive letters. The
  -- first face changes from the first summand to the second on the
  -- unit part; on the positive part every face is an actual merge.
  module F = Leading.At B boundary first two (λ r → Dual.At.square-zero range r d)
  open F public using (unit-leading; positive-leading; on-unit; on-positive; augmentation; augmentation-square; boundary-square;
                        extra; section; covers; bottom; contraction; lift-bottom; lift-cycle)
    renaming (F to free-leading; d to differential)
