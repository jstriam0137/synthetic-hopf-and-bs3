{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSixthTernary where

-- The complementary summand π₂₅(S¹¹) is binary. The odd James
-- splitting therefore transports the marked line on S⁵ to S⁶.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import ChosenCharts using (C)
open import PrimeTransfer using (module Along)
open import MultipleLift using (Divides)
open import PrimaryHeight using (cancel)
open import PeriodCharts using (period; along; both)
open import RelativeMultiple using (Killed)
open import FourteenSelected using (twenty-five-eleven)
import OddJamesSuspension
import NineteenFifthTernary as Lower

G = π'Gr 24 (S₊∙ 6)
comm = π'-comm 23 {A = S₊∙ 6}
module Primary = Torsion G comm 3
private module Step = OddJamesSuspension.At 1 3 (inverse 3 2 2 1 refl) 18
E = Step.E

abstract
  square : Divides 3 E
  square = Step.divide (λ x t → cancel {Step.High} 3 16 (inverse 3 16 1 5 refl) x t (binary x))
    where
    binary : Killed 16 Step.High
    binary = along 16 twenty-five-eleven (both {C 16} {C 2} 16 (period 15 1) (period 1 8))

private module Transfer = Along 3 Lower.comm comm E square Lower.reduced
open Transfer public using (equivalence; reduce) renaming (target to reduced)

chart : GroupEquiv (C 3) Primary.group
chart = compGroupEquiv Lower.chart equivalence

generator = fst E Lower.generator

marked : fst (fst (fst chart) fone) ≡ generator
marked = refl

twenty-five-six : GroupEquiv (C 3) Primary.group
twenty-five-six = chart
