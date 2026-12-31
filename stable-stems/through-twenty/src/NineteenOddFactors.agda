{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenOddFactors where

-- The odd factor is C₁₁ times exactly the 3-primary subgroup.

open import Cubical.Foundations.Prelude
open import StemSeven.TorsionTransfer using (inverse)

private module NineteenOddChart where
  -- The marked 11-primary generator splits off as a direct summand
  -- even before the calculation at three is complete.
  open import Cubical.Data.Fin.Base using (fone)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv)
  open import StableStems.Range using (module Stem)
  open import ChosenCharts using (C; _⊕_)
  open import StableInduction using (V)
  open import PositiveStableFiniteness using (generated)
  open import FirstPrimeCharts using (module Eleven)
  open import PrimeTransfer using (Reduced)
  open import PrimaryVanishing using (Free)
  import DyadicSplitting
  import OddSupport
  import StemSeven.CoprimeSplit as CRT
  import NineteenOddSupport as Support

  module Base = DyadicSplitting.For (V 19) 4
  module A = OddSupport.For.AtPrimes (V 19) 4 11 3
    (inverse 11 2 6 1 refl) (inverse 3 2 2 1 refl) (inverse 11 3 4 1 refl)
  module Q = A.Q
  module I = Eleven.Stable 0
  G = Stem.G 19 0
  L = Base.L
  Model = C 11 ⊕ Q.group
  private
    module B = GroupStr (snd G)
    module T = GroupStr (snd Q.group)
    module P = OddSupport.For (V 19) 4

  module R = P.M 3

  module Given (divide : Base.Halves) (five : Free 5 G) (seven : Free 7 G) where
    private
      module Away = Support.At G five seven (λ i h → Support.High.stable i h 0)
      module X = A.Given (generated 19) divide I.reduced Away.outside

    chart : GroupEquiv Model L
    chart = compGroupEquiv (CRT.product I.chart idGroupEquiv) X.chart

    abstract
      marked : fst (fst (fst chart) (fone , T.1g)) ≡ I.generator
      marked = B.·IdR _ ∙ I.at-one

    complete : Reduced 3 G → GroupEquiv (C 3) R.group → GroupEquiv (C 11 ⊕ C 3) L
    complete h e = compGroupEquiv (CRT.product idGroupEquiv (compGroupEquiv e (Q.chart h))) chart

open import HigherBinary using (module Stem19)
open NineteenOddChart public using (module Q; module I; module R; Model; L)

import NineteenAway
import NineteenFive

module Seven = NineteenAway.At 7 (inverse 7 2 4 1 refl) (inverse 7 3 5 2 refl)
  (inverse 7 5 3 2 refl) (inverse 7 11 2 3 refl)
open NineteenOddChart.Given Stem19.halves (NineteenFive.stable 0) (Seven.stable 0)
  public using (chart; marked; complete)
