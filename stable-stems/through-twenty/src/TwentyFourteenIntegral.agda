{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyFourteenIntegral where

-- Put the three Whitehead axes beside the classes from S⁷ and S⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StemSeven.TorsionTransfer using (inverse)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ChosenCharts using (C; _⊕_)
open import StableStems.Range using (module Stem)
open import MarkedSeventh using (seventh-stem-at-one)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import UnstableInduction using (module At)
open import PowerTorsion using (reduced-power)
open import TwentyPrimeRange using (module High; module Gap)
open import TwentyRimBound using (A; module B; P₁₄)
open import TwentyEvenTernary renaming (module Fourteen to Ternary) using ()
open import TwentyEvenFive renaming (module Fourteen to Five) using ()
import MarkedPrimaryAssembly as Sum
import OddPrimeAlternatives
import TwentySeven as Seven
import TwentyFourteenBinary as D

Model = D.Model ⊕ (C 5 ⊕ (C 3 ⊕ C 3))

private
  module M = Sum.At.Pair (At.G 12 20) 3 3 3
    (inverse 5 2 3 1 refl) (inverse 3 2 2 1 refl) (inverse 5 3 2 1 refl)
  module O = OddPrimeAlternatives.At (A 14) 5 (inl refl) (inr Seven.fourteen)
    (inr (Gap.even-sphere 5)) (λ i h → High.EvenAt.free i h 5)

module With (u : D.Long) where
  private
    module V = D.With u
    module Y = M.Axes (C 3 ⊕ C 3) B.bounded₁₄ (reduced-power 2 4 (A 14) V.exponent) O.outside
      Five.reduced Five.chart (compGroupEquiv Ternary.chart (M.S.Q.chart Ternary.reduced))
    module S = Y.With V.chart

  chart : GroupEquiv Model (A 14)
  chart = S.table
  private
    w : ℕ → fst (A 14)
    w k = fst P₁₄ (pos k ℤ[ Stem.G 7 18 ]· ∣ σ 18 ∣₂)
    read : fst Model → fst (A 14)
    read = fst (fst chart)

  abstract
    two : read ((fone , fzero) , fzero , fzero , fzero) ≡ w 15
    two = S.binary (fone , fzero) ∙ V.first fone ∙ cong (fst P₁₄)
      (GroupStr.·IdR (snd (Stem.G 7 18)) B.Seventh.g
        ∙ cong (pos 15 ℤ[ Stem.G 7 18 ]·_) (seventh-stem-at-one 18))

    five : read ((fzero , fzero) , fone , fzero , fzero) ≡ w 48
    five = S.other ∙ Five.projection

    three : read ((fzero , fzero) , fzero , fzero , fone) ≡ w 80
    three = S.three (fzero , fone) ∙ Ternary.projection

    long : read ((fzero , fone) , fzero , fzero , fzero) ≡ V.x
    long = S.binary (fzero , fone) ∙ V.last

abstract
  thirty-four-fourteen : T.∥ GroupEquiv Model (A 14) ∥₁
  thirty-four-fourteen = T.map With.chart D.long
