{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthPrimaryInputs where

-- Combine the low-dimensional charts to obtain the exponent bounds 2 and 2520.

open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StemSeven.Cyclic120 using (module Chart)
open import ChosenCharts using (C; _⊕_)
open import RelativeMultiple using (Killed)
open import PrimaryHeight using (Threshold)
open import PeriodCharts using (period; along; both; times)
open import RimThreeHeight using (J₂; A; K; Covers; module At)
import RimWedge as W

A₃ = π'Gr 16 (S₊∙ 3)
A₇ = π'Gr 17 (S₊∙ 7)
P = C 8 ⊕ C 2 ⊕ C 3

abstract
  two : GroupEquiv (C 2 ⊕ C 2) (π'Gr 20 (S₊∙ 13)) → Killed 2 (π'Gr 20 (S₊∙ 13))
  two e = along 2 e (both {C 2} {C 2} 2 (period 1 1) (period 1 1))

  height : T.∥ GroupEquiv P W.H ∥₁ → GroupEquiv (C 240) K → GroupEquiv (A₇ ⊕ A₃) A →
    Killed 504 A₇ → Killed 30 A₃ → Covers → Threshold 3 27 J₂
  height h t e a b = At.bound seven (Chart.period 239 K t) four
    where
    seven : Killed 24 W.H
    seven x = T.rec (S.squash₂ _ _) (λ c → along 24 c
      (both {C 8} {C 2 ⊕ C 3} 24 (period 7 3)
        (both {C 2} {C 3} 24 (period 1 12) (period 2 8))) x) h
    four : Killed 2520 A
    four = along 2520 e (both {A₇} {A₃} 2520 (times {A₇} 5 504 a) (times {A₃} 84 30 b))
