{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module VerifyNineteen where

-- NineteenIntegral combines the two stable Toda classes with
-- the James generator at 3 and the first class at 11.

open import Summary using (StemNineteen)
import NineteenIntegral
import EighteenBottomMarked
import NineteenThirdLow
import NineteenLowIntegral
import NineteenCentralIntegral
import NineteenMiddleIntegral

diagonal : StemNineteen
StemNineteen.stable diagonal = NineteenIntegral.nineteenth-stem
StemNineteen.twenty-one-two diagonal = EighteenBottomMarked.twenty-one-two
StemNineteen.twenty-two-three diagonal = NineteenThirdLow.twenty-two-three
StemNineteen.twenty-three-four diagonal = NineteenThirdLow.twenty-three-four
StemNineteen.twenty-four-five diagonal = NineteenLowIntegral.twenty-four-five
StemNineteen.twenty-five-six diagonal = NineteenLowIntegral.twenty-five-six
StemNineteen.twenty-six-seven diagonal = NineteenLowIntegral.twenty-six-seven
StemNineteen.twenty-seven-eight diagonal = NineteenLowIntegral.twenty-seven-eight
StemNineteen.twenty-eight-nine diagonal = NineteenLowIntegral.twenty-eight-nine
StemNineteen.twenty-nine-ten diagonal = NineteenLowIntegral.twenty-nine-ten
StemNineteen.thirty-eleven diagonal = NineteenCentralIntegral.thirty-eleven
StemNineteen.thirty-one-twelve diagonal = NineteenCentralIntegral.thirty-one-twelve
StemNineteen.thirty-two-thirteen diagonal = NineteenMiddleIntegral.thirty-two-thirteen
StemNineteen.thirty-three-fourteen diagonal = NineteenMiddleIntegral.thirty-three-fourteen
StemNineteen.thirty-four-fifteen diagonal = NineteenIntegral.thirty-four-fifteen
StemNineteen.thirty-five-sixteen diagonal = NineteenIntegral.thirty-five-sixteen
StemNineteen.thirty-six-seventeen diagonal = NineteenIntegral.thirty-six-seventeen
StemNineteen.thirty-seven-eighteen diagonal = NineteenIntegral.thirty-seven-eighteen
StemNineteen.thirty-eight-nineteen diagonal = NineteenIntegral.thirty-eight-nineteen
StemNineteen.thirty-nine-twenty diagonal = NineteenIntegral.thirty-nine-twenty
