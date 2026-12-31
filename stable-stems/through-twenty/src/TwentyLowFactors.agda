{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyLowFactors where

-- The third and fifth primary parts in stem 20 are fixed
-- independently of the choices made in the binary calculation.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StemSeven.TorsionTransfer using (inverse)
open import PowerTorsion using (ExponentBound; reduced-power)
open import ChosenCharts using (C; _⊕_)
open import OddSphereFiniteness using (module Odd)
open import UnstableInduction using (module At)
open import TwentyPrimeRange using (module High; module Only; module Gap)
import MarkedPrimaryAssembly as Sum
import OddPrimeAlternatives
import TwentyFive as Five
import TwentySeven as Seven
import TwentyEvenFive as Even
import TwentyFifthTernary as T₅
import TwentySixthTernary as T₆
import TwentySixthExact

module F₅ (period : ExponentBound 2 2 T₅.G) where
  private
    module A = Sum.At.Single (At.G 3 20) 0 3 (inverse 3 2 2 1 refl)
    module O = Only T₅.G Five.five Seven.five (Gap.odd-sphere 1)
      (λ i h → High.odd i h 1)
  open A.Axes (C 3) (Odd.bounded 1 19) (reduced-power 2 1 T₅.G period) O.outside
    (compGroupEquiv T₅.chart (A.S.Q.chart T₅.reduced)) public using (module With)

module F₆ (period : ExponentBound 2 32 T₆.G) where
  private
    module A = Sum.At.Pair (At.G 4 20) 4 3 3
      (inverse 5 2 3 1 refl) (inverse 3 2 2 1 refl) (inverse 5 3 2 1 refl)
    module O = OddPrimeAlternatives.At T₆.G 5 (inl refl) (inr Seven.six)
      (inr (Gap.even-sphere 1)) (λ i h → High.EvenAt.free i h 1)
    module L = A.Axes (C 3 ⊕ C 3) TwentySixthExact.finite (reduced-power 2 5 T₆.G period) O.outside
      Even.Six.reduced Even.Six.chart (compGroupEquiv T₆.chart (A.S.Q.chart T₆.reduced))

  module With {P : Group₀} (f : GroupEquiv P (Sum.At.X.X.group (At.G 4 20) 4)) where
    open L.With f public using (table; binary; three; value) renaming (other to five)
