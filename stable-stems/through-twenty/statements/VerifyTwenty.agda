{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module VerifyTwenty where

-- The five lower spheres use their own charts. From S⁷ on, the
-- equivalences use the selected generator of the stable group.

open import Summary using (StemTwenty)
import TwentyExplicit
open TwentyExplicit using (module Diagonal)
import NineteenThirdLow
import TwentyThird
import TwentySixthMarked

diagonal : StemTwenty
StemTwenty.stable diagonal = TwentyExplicit.twentieth-stem
StemTwenty.twenty-two-two diagonal = NineteenThirdLow.twenty-two-two
StemTwenty.twenty-three-three diagonal = TwentyThird.twenty-three-three
StemTwenty.twenty-four-four diagonal = TwentyThird.twenty-four-four
StemTwenty.twenty-five-five diagonal = TwentySixthMarked.twenty-five-five
StemTwenty.twenty-six-six diagonal = TwentySixthMarked.twenty-six-six
StemTwenty.twenty-seven-seven diagonal = Diagonal.twenty-seven-seven
StemTwenty.twenty-eight-eight diagonal = Diagonal.twenty-eight-eight
StemTwenty.twenty-nine-nine diagonal = Diagonal.twenty-nine-nine
StemTwenty.thirty-ten diagonal = Diagonal.thirty-ten
StemTwenty.thirty-one-eleven diagonal = Diagonal.thirty-one-eleven
StemTwenty.thirty-two-twelve diagonal = Diagonal.thirty-two-twelve
StemTwenty.thirty-three-thirteen diagonal = Diagonal.thirty-three-thirteen
StemTwenty.thirty-four-fourteen diagonal = Diagonal.thirty-four-fourteen
StemTwenty.thirty-five-fifteen diagonal = Diagonal.thirty-five-fifteen
StemTwenty.thirty-six-sixteen diagonal = Diagonal.thirty-six-sixteen
StemTwenty.thirty-seven-seventeen diagonal = Diagonal.thirty-seven-seventeen
StemTwenty.thirty-eight-eighteen diagonal = Diagonal.thirty-eight-eighteen
StemTwenty.thirty-nine-nineteen diagonal = Diagonal.thirty-nine-nineteen
StemTwenty.forty-twenty diagonal = Diagonal.forty-twenty
StemTwenty.forty-one-twenty-one diagonal = Diagonal.forty-one-twenty-one
