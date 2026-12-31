{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhJamesInputs where

-- Supply the exponent and suspension image bounds for the James calculation.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; K; P)
open import RelativeMultiple using (Killed)
open import MultipleLift using (Divides)
open import PeriodCharts using (period; along; both)
import TorsionLifts

A = π'Gr 19 (S₊∙ 11)
B = π'Gr 21 (S₊∙ 11)
f = suspMapπ'Hom {A = S₊∙ 9} 19
g = suspMapπ'Hom {A = S₊∙ 10} 20
e = compGroupHom f g

abstract
  nine : GroupEquiv P A → Killed 2 A
  nine c = along 2 c (both {C 2} {K} 2 (period 1 1)
    (both {C 2} {C 2} 2 (period 1 1) (period 1 1)))

  cover : GroupEquiv (C 504) B → Divides 9 e →
    (x : fst B) → isInIm g (pos 56 ℤ[ B ]· x)
  cover c div x = T.map (λ { (v , t , p) → fst f v , p })
    (TorsionLifts.lift e 9 div _ (sym (multiply B x 9 56) ∙ Chart.period 503 B c x))
