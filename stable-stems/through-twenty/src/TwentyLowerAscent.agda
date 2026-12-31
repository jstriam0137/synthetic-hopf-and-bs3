{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyLowerAscent where

-- The two James cuts propagate lower estimates up to S⁷.
-- When that bound is sharp, the reverse inequalities determine
-- the two intervening sizes and an ordered binary chart on S⁵.

open import BinaryAscent using (Lower)
open import TwentyThird using (twenty-three-three)

private module TwentyBottomSizes where
  open import TwentySixthExact using (A₅; A₆; c₅; c₆)
  open import FifteenComplete using (twenty-six-eleven)
  open import SixteenEleven using (twenty-seven-eleven)
  open import NineteenFifthMono using (mono)
  import TwentyFourthLower
  import TwentySixthLower

  module Via = TwentySixthLower.From twenty-six-eleven twenty-seven-eleven mono using (ascent; descent)
  open Via public using (descent; ascent)

  abstract
    five : Lower {A₅} 8 c₅
    five = TwentyFourthLower.five twenty-three-three

    six : Lower {A₆} 128 c₆
    six = ascent five

open import BinaryBounds using (Upper)
open TwentyBottomSizes public using (five; six)
open import TwentySeventhCut using (A₆; A₇; c₆; c₇)
open import TwentySixthExact using (A₅; c₅)
import TwentySeventhCut
import TwentyFifthBinarySelection

abstract
  seven : Lower {A₇} 8 c₇
  seven = TwentySeventhCut.seven six

module With (b : Upper {A₇} 8 c₇) where
  abstract
    upper-six : Upper {A₆} 128 c₆
    upper-six = TwentySeventhCut.six b

    upper-five : Upper {A₅} 8 c₅
    upper-five = TwentyBottomSizes.descent upper-six

  module Five = TwentyFifthBinarySelection.With.At twenty-three-three upper-five
