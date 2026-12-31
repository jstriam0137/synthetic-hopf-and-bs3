{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenUpperIntegral where

-- The marked lift of the Whitehead square gives a cyclic tower
-- of orders 8, 4 and 2 over the constant two stable axes.

open import Cubical.Foundations.Prelude
open import ChosenCharts using (C; _⊕_)

private module EighteenUpperMarked where
  -- Specified upper charts and their binary torsion subgroups.
  open import Cubical.Data.Nat using (ℕ; _+_; _^_)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StableStems.Range using (module Stem)
  open import RelativeMultiple using (Killed)
  open import ThreeByThree using (Period)
  open import PeriodCharts using (period; both)
  open import HigherBinary using (module Stem18)
  open import DyadicSummand using (associate; module At)
  open import EighteenUpperColumns using (A₁₇; A₁₈; A₁₉)
  import EighteenUpperCharts as L
  open import EighteenWhiteheadChoice public using
    (generator; suspends; on₁₇; on₁₈; generator₁₇; generator₁₈; suspension; stable₁₇; stable₁₈)

  D = C 8 ⊕ C 2
  private
    abstract
      base : Killed 8 D
      base = both {C 8} {C 2} 8 (period 7 1) (period 1 4)

    c₁₇ = π'-comm 33 {A = S₊∙ 17}
    c₁₈ = π'-comm 34 {A = S₊∙ 18}
    module X = At 3 c₁₇ (both {C 8} {D} 8 (period 7 1) base) Stem18.odd (compGroupEquiv associate on₁₇)
    module Y = At 3 c₁₈ (both {C 4} {D} 8 (period 3 2) base) Stem18.odd (compGroupEquiv associate on₁₈)

  thirty-five-seventeen : GroupEquiv (C 8 ⊕ L.Model) A₁₇
  thirty-five-seventeen = on₁₇

  thirty-six-eighteen : GroupEquiv (C 4 ⊕ L.Model) A₁₈
  thirty-six-eighteen = on₁₈

  seventeen : GroupEquiv (C 8 ⊕ C 8 ⊕ C 2) (Torsion.group A₁₇ c₁₇ 8)
  seventeen = X.chart

  eighteen : GroupEquiv (C 4 ⊕ C 8 ⊕ C 2) (Torsion.group A₁₈ c₁₈ 8)
  eighteen = Y.chart

open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd; idGroupEquiv)
open import EighteenIntegral using (erase; Model; eighteenth-stem)
open import EighteenUpperColumns using (A₁₇; A₁₈; A₁₉; E₁₇; E₁₈; E₁₉; w)
module M = EighteenUpperMarked
import EighteenNineteen as N

thirty-five-seventeen : GroupEquiv (C 8 ⊕ Model) A₁₇
thirty-five-seventeen = compGroupEquiv (GroupEquivDirProd idGroupEquiv erase) M.on₁₇

thirty-six-eighteen : GroupEquiv (C 4 ⊕ Model) A₁₈
thirty-six-eighteen = compGroupEquiv (GroupEquivDirProd idGroupEquiv erase) M.on₁₈

thirty-seven-nineteen : GroupEquiv (C 2 ⊕ Model) A₁₉
thirty-seven-nineteen = compGroupEquiv (GroupEquivDirProd idGroupEquiv erase) N.thirty-seven-nineteen

private module D = GroupStr (snd Model)

abstract
  first₁₇ : fst (fst thirty-five-seventeen) (fone , D.1g) ≡ M.generator
  first₁₇ = M.generator₁₇

  first₁₈ : fst (fst thirty-six-eighteen) (fone , D.1g) ≡ fst E₁₇ M.generator
  first₁₈ = M.generator₁₈

  first₁₉ : fst (fst thirty-seven-nineteen) (fone , D.1g) ≡ w
  first₁₉ = N.square

  suspension : (a : fst Model) →
    fst E₁₇ (fst (fst thirty-five-seventeen) (GroupStr.1g (snd (C 8)) , a)) ≡
    fst (fst thirty-six-eighteen) (GroupStr.1g (snd (C 4)) , a)
  suspension = M.suspension

  projection : (x : fst (C 2 ⊕ Model)) →
    fst E₁₉ (fst (fst thirty-seven-nineteen) x) ≡ fst (fst (eighteenth-stem 0)) (snd x)
  projection (v , t) = N.suspension (v , fst (fst erase) t)
