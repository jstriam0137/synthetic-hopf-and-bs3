{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifteenOddMarked where

-- Both odd axes of stem fifteen are now obtained by iterated
-- suspension of the marked classes on S³.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd)
open import ChosenCharts using (C)
open import FifteenBinary using (L)
open import FifteenOdd using (Odd; module Primary; equivalence; identify)
open import OddLower15 using (lift₃)
import FifteenCubicMark as Three
import FifteenThirdFiveMark as Five

fifth : GroupEquiv (C 5) Primary.group
fifth = compGroupEquiv Five.chart equivalence

generator = fst lift₃ Five.value
one : fst (fst (fst fifth) fone) ≡ generator
one = cong (fst lift₃) Five.at-one

odd : GroupEquiv Odd L
odd = compGroupEquiv (GroupEquivDirProd Three.stable fifth) identify
