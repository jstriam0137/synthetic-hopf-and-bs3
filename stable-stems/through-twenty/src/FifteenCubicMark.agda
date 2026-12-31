{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenCubicMark where

-- The marked order-three lift on S³ depends only on the component
-- of the normalized third James invariant. All later orientations
-- are obtained by suspension of this single choice.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
import Cubical.HITs.SetTruncation as T
open import GroupEquivalenceDescent using (equiv-set)
open import ChosenCharts using (C)
open import CubicMarked using (root)
open import ThirdCubicInvariant using (chosen)
import FifteenThird as X
import FifteenFifth as F
import FifteenSeventh as S
import FifteenNinth as N
import FifteenCubic as A

abstract
  three : GroupEquiv (C 3) X.Primary.group
  three = T.rec equiv-set (λ { (h , a) → X.Mark.chart root h a }) chosen

five : GroupEquiv (C 3) F.Primary.group
five = compGroupEquiv three F.equivalence

seven : GroupEquiv (C 3) S.Primary.group
seven = compGroupEquiv five S.equivalence

nine : GroupEquiv (C 3) N.Primary.group
nine = compGroupEquiv seven N.equivalence

stable : GroupEquiv (C 3) A.Primary.group
stable = compGroupEquiv three A.equivalence

α = fst (fst (fst three) fone)
generator = fst A.E¹⁴ α

one : fst (fst (fst stable) fone) ≡ generator
one = refl
