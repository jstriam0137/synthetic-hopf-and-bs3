{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyCyclicFactors where

-- Integral assembly on S⁷, S⁸ and S⁹ in stem twenty. An order-eight
-- coordinate fixes the binary chart. The ternary axes are the
-- classes suspended from S⁵ and, on S⁸, the James commutator.
open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; GroupEquivDirProd; idGroupEquiv)
open import StemSeven.TorsionTransfer using (Comm; inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; _⊕_)
open import PrimeTransfer using (Reduced)
open import BinaryBounds using (Upper)
open import DyadicScale using (doubles)
open import BinaryPairChart using (module Full)
open import OddSphereFiniteness using (module Odd)
open import UnstableInduction using (module At)
open import TwentyPrimeRange using (module High; module Only; module Gap)
open import TwentyEightNine using (A₇; A₈; A₉; c₇; c₈; c₉)
import Cubical.HITs.PropositionalTruncation as T
import MarkedPrimaryAssembly as Sum
open import CyclicFactors public using () renaming (module Split24 to CRT)
import DyadicSummand
import TwentyFive as Five
import TwentyEvenFive as Even
import TwentySeven as Seven
import TwentySevenEight
import TwentySeventhTernary as T₇
import TwentyEighthTernary as T₈
import TwentyNinthTernary as T₉

private
  module A₁ = Sum.At.Single (At.G 5 20) 2 3 (inverse 3 2 2 1 refl)
  module A₂ = Sum.At.Single (At.G 6 20) 2 3 (inverse 3 2 2 1 refl)
  module A₃ = Sum.At.Single (At.G 7 20) 2 3 (inverse 3 2 2 1 refl)
  abstract
    small : {G : Group₀} (c : Comm G) → Upper {G} 8 c →
      GroupEquiv (C 8) (Torsion.group G c 8) → Reduced 8 G
    small {G} c b f x p = Full.exponent {G} c 3 8 b (fst f)
      (x , T.∣ 6 , doubles G 6 x ∙ multiply G x 8 8 ∙ p ∣₁)

module S₇ (b : Upper {A₇} 8 c₇) (f : GroupEquiv (C 8) (Torsion.group A₇ c₇ 8)) where
  private
    module O = Only A₇ Five.seven Seven.seven (Gap.odd-sphere 2)
      (λ i h → High.odd i h 2)
    module V = A₁.Axes (C 3) (Odd.bounded 2 19) (small c₇ b f) O.outside
      (compGroupEquiv T₇.chart (A₁.S.Q.chart T₇.reduced))
  open V.With f public
  chart : GroupEquiv (C 24) A₇
  chart = compGroupEquiv CRT.chart table

module S₈ (b : Upper {A₈} 8 c₈) (f : GroupEquiv (C 8) (Torsion.group A₈ c₈ 8)) where
  private
    module O = Only A₈ Even.eight Seven.eight (Gap.even-sphere 2)
      (λ i h → High.EvenAt.free i h 2)
    module V = A₂.Axes (C 3 ⊕ C 3) TwentySevenEight.finite (small c₈ b f) O.outside
      (compGroupEquiv T₈.chart (A₂.S.Q.chart T₈.reduced))
  open V.With f public
  chart : GroupEquiv (C 24 ⊕ C 3) A₈
  chart = compGroupEquiv (GroupEquivDirProd CRT.chart idGroupEquiv)
    (compGroupEquiv DyadicSummand.associate table)

module S₉ (b : Upper {A₉} 8 c₉) (f : GroupEquiv (C 8) (Torsion.group A₉ c₉ 8)) where
  private
    module O = Only A₉ Five.nine Seven.nine (Gap.odd-sphere 3)
      (λ i h → High.odd i h 3)
    module V = A₃.Axes (C 3) (Odd.bounded 3 19) (small c₉ b f) O.outside
      (compGroupEquiv T₉.chart (A₃.S.Q.chart T₉.reduced))
  open V.With f public
  chart : GroupEquiv (C 24) A₉
  chart = compGroupEquiv CRT.chart table
