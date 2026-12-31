{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenLowerBounds where

-- The cost of the old E₉ and E₆ kernels is recovered by the
-- Hopf maps on the next diagonal. At S⁸ the extra factor is
-- precisely the binary part of the eleventh stem.
open import BinaryBounds using (Upper)
open import EighteenBinaryBounds using (A; c)
import EighteenTenBound as T
import EighteenNineBound as N
import EighteenEightBound as E
import EighteenSixBound as S
import EighteenFifthBound as F

abstract
  ten : Upper {A 10} 32 (c 10)
  ten = T.upper

  nine : Upper {A 9} 16 (c 9)
  nine = N.upper ten

  eight : Upper {A 8} 128 (c 8)
  eight = E.eight nine

  seven : Upper {A 7} 16 (c 7)
  seven = E.seven nine

  six : Upper {A 6} 32 (c 6)
  six = S.upper seven

  five : Upper {A 5} 32 (c 5)
  five = F.upper six
