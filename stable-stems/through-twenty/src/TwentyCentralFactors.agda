{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyCentralFactors where

-- For S¹¹ and S¹³ combine the long binary axis with the order-three
-- suspension from S⁵, leaving the additional involutions unchanged.
open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; invGroupEquiv; idGroupEquiv; GroupEquivDirProd)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import ChosenCharts using (C; _⊕_)
open import OddSphereFiniteness using (module Odd)
open import UnstableInduction using (module At)
open import PowerTorsion using (ExponentBound; reduced-power)
open import TwentyPrimeRange using (module Only; module Gap; module High)
open import TwentyRimBound using (A; c)
open import TwentyCyclicFactors using (module CRT)
import DyadicSummand
import MarkedPrimaryAssembly as Sum
import TwentyFive as Five
import TwentySeven as Seven
open import TwentyOddTernary using (module Thirteen; module Eleven)

join : (K : Group₀) → GroupEquiv (K ⊕ C 24) ((K ⊕ C 8) ⊕ C 3)
join K = compGroupEquiv (GroupEquivDirProd idGroupEquiv CRT.chart)
  (invGroupEquiv (DyadicSummand.associate {K} {C 8} {C 3}))

module OnEleven (K : Group₀)
  (period : ExponentBound 2 8 (A 11))
  (e : GroupEquiv (K ⊕ C 8) (Torsion.group (A 11) (c 11) 8)) where
  private

    module M = Sum.At.Single (At.G 9 20) 2 3 (inverse 3 2 2 1 refl) using (module Axes; module S)
    module O = Only (A 11) Five.eleven Seven.eleven (Gap.odd-sphere 4)
      (λ a h → High.odd a h 4) using (outside)
    module L = M.Axes (C 3) (Odd.bounded 4 19) (reduced-power 2 3 (A 11) period) O.outside
      (compGroupEquiv Eleven.chart (M.S.Q.chart Eleven.reduced)) using (module With)
  open L.With e public using (table; binary; three; value)

  chart : GroupEquiv (K ⊕ C 24) (A 11)
  chart = compGroupEquiv (join K) table

module OnThirteen (K : Group₀)
  (period : ExponentBound 2 8 (A 13))
  (e : GroupEquiv (K ⊕ C 8) (Torsion.group (A 13) (c 13) 8)) where
  private

    module M = Sum.At.Single (At.G 11 20) 2 3 (inverse 3 2 2 1 refl) using (module Axes; module S)
    module O = Only (A 13) Five.thirteen Seven.thirteen (Gap.odd-sphere 5)
      (λ a h → High.odd a h 5) using (outside)
    module L = M.Axes (C 3) (Odd.bounded 5 19) (reduced-power 2 3 (A 13) period) O.outside
      (compGroupEquiv Thirteen.chart (M.S.Q.chart Thirteen.reduced)) using (module With)
  open L.With e public using (table; binary; three; value)

  chart : GroupEquiv (K ⊕ C 24) (A 13)
  chart = compGroupEquiv (join K) table
