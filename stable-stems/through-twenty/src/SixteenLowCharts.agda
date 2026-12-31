{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenLowCharts where

-- Use the same Moore lift as the ninth diagonal. The three
-- coordinates on S³ are the suspended involution, μ₃σ₁₂ and
-- the ternary product.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd)
open import NineDetector using (Choice)
open import EpsilonSigma using (next)
open import JamesMuPoint using (m)
open import KleinKernel using (Klein)
open import ThirteenLow using (module Hopf)
open import ThirteenOctonionic using (twenty-seven)
open import UnstableClient using (quaternionic)
open import SixteenThirdIntegral using (P; Q)
open import SixteenEntrance using (bound; module Low; comparison)
open import SixteenJamesKernel using (u)
open import SixteenFourthSplitting using (E²)
import SixteenJamesAxes
import SixteenThird
import ReflectingJamesReadout as James

module Axes = SixteenJamesAxes.At bound James.james James.comparison
module Coordinates = Low.Mark Axes.chart

nineteen-three : GroupEquiv P (π'Gr 18 (S₊∙ 3))
nineteen-three = Coordinates.chart

nineteen-two : GroupEquiv P (π'Gr 18 (S₊∙ 2))
nineteen-two = compGroupEquiv nineteen-three (Hopf.chart 16)

twenty-four : GroupEquiv Q (π'Gr 19 (S₊∙ 4))
twenty-four = compGroupEquiv (GroupEquivDirProd twenty-seven nineteen-three) (quaternionic 18)

twenty-one-five : GroupEquiv Klein (π'Gr 20 (S₊∙ 5))
twenty-one-five = compGroupEquiv Axes.chart comparison

abstract
  first : fst (fst nineteen-three) ((fone , fzero) , fzero) ≡ u
  first = Coordinates.first _ ∙ Axes.first

  second : fst (fst nineteen-three) ((fzero , fone) , fzero) ≡ fst next m
  second = Coordinates.first _ ∙ Axes.second

  ternary : fst (fst nineteen-three) ((fzero , fzero) , fone) ≡ SixteenThird.generator
  ternary = Coordinates.ternary ∙ SixteenThird.marked

  suspends : (i : fst Klein) → fst E² (fst (fst nineteen-three) (i , fzero))
    ≡ fst (fst twenty-one-five) i
  suspends i = cong (fst E²) (Coordinates.first i)

  independent : (a : Choice) → fst next (fst a) ≡ fst (fst nineteen-three) ((fzero , fone) , fzero)
  independent a = SixteenJamesAxes.independent a ∙ sym second
