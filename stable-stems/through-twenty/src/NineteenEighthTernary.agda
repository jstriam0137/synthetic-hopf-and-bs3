{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenEighthTernary where

-- The complementary summand π₂₇(S¹⁵) vanishes. The odd James
-- splitting therefore transports the marked line on S⁷ to S⁸.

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
import TwelfthStable
import OddJamesSuspension
import NineteenSeventhTernary as Lower

G = π'Gr 26 (S₊∙ 8)
comm = π'-comm 25 {A = S₊∙ 8}
module Primary = Torsion G comm 3
private module Step = OddJamesSuspension.At 2 3 (inverse 3 2 2 1 refl) 18
E = Step.E

abstract
  square : Divides 3 E
  square = Step.divide (λ x _ → isContr→isProp (TwelfthStable.stable 1) _ _)

private module Transfer = Along 3 Lower.comm comm E square Lower.reduced
open Transfer public using (equivalence; reduce) renaming (target to reduced)

chart : GroupEquiv (C 3) Primary.group
chart = compGroupEquiv Lower.chart equivalence

generator = fst E Lower.generator

marked : fst (fst (fst chart) fone) ≡ generator
marked = refl

twenty-seven-eight : GroupEquiv (C 3) Primary.group
twenty-seven-eight = chart
