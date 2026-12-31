{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenNineSigma where

-- σ₁₁ kills the eighth stem. Moving a final η across the
-- suspension gives a class in ker E₁₀, to which the cyclic
-- divisibility calculation applies.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StableStems.Range using (module Stem)
open import BS3OctonionicProjection using (projection)
open import HigherStems.HopfPrimary using (σ)
open import LowProducts using (η)
open import NineProducts using (by-η)
open import SuspensionComposition using (iterate; raise; module Post)
open import ThreeByThree using (send)
open import SixteenNineExact using (E₁₀)
import FifteenSigmaColumn
import FifteenThroughSeven
import RightSuspension
import StemSeven.EtaPre as Pre
import SeventeenNinePeriod as Period
open IsGroupHom

σ₁₀ = π'∘∙Hom 25 (σ 1)
η₉σ₁₀ = compGroupHom σ₁₀ (π'∘∙Hom 25 (η 6))
up = iterate 19 10 6

private
  module A = RightSuspension.Along 17 18 10 (η 15)
  module B = Pre.With (raise 18 17 7 (η 15))
  σ₁₁ = π'∘∙Hom 25 (σ 2)
  post = π'∘∙Hom 26 (σ 2)
  step = iterate 17 9 1

  abstract
    eighth : (x : fst (Stem.G 8 0)) → isInKer σ₁₁ (fst (iterate 17 9 8) x)
    eighth x = let y = fst (iterate 17 9 5) x
      in sym (Post.natural 22 14 7 projection 3 y)
         ∙ FifteenSigmaColumn.killed FifteenThroughSeven.injective y

    suspension : (x : fst (Stem.G 8 0)) → isInKer E₁₀ (fst σ₁₀ (fst up (fst by-η x)))
    suspension x = Post.natural 25 16 9 (σ 1) 1 (fst up (fst by-η x))
      ∙ cong (fst post) (A.natural 7 (fst step x))
      ∙ B.commute (σ 2) (fst (iterate 17 9 8) x)
      ∙ cong (fst (B.At.by (S₊∙ 11))) (eighth x)
      ∙ pres1 (snd (B.At.by (S₊∙ 11)))

abstract
  killed : (x : fst (Stem.G 8 0)) → isInKer η₉σ₁₀ (fst up (fst by-η x))
  killed x = Period.invisible _ (suspension x)
    (send {n = 2} σ₁₀ _ (Period.two (fst up (fst by-η x))))
