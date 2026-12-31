{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module VerifyEighteen where

-- Use the marked ν* and the surviving filtration-ten class for
-- the stable group. The S² entry again uses the Hopf fibration.

open import Summary using (StemEighteen)
import EighteenIntegral
import SeventeenLowMarked
import EighteenBottomMarked
import EighteenFiveSixMarked
import EighteenSevenEightMarked
import EighteenNineIntegral
import EighteenTenMarked
import EighteenElevenIntegral
import EighteenTwelveMarked
import EighteenRimIntegral
import EighteenUpperIntegral

diagonal : StemEighteen
StemEighteen.stable diagonal = EighteenIntegral.eighteenth-stem
StemEighteen.twenty-two diagonal = SeventeenLowMarked.twenty-two
StemEighteen.twenty-one-three diagonal = EighteenBottomMarked.twenty-one-three
StemEighteen.twenty-two-four diagonal = EighteenBottomMarked.twenty-two-four
StemEighteen.twenty-three-five diagonal = EighteenFiveSixMarked.twenty-three-five
StemEighteen.twenty-four-six diagonal = EighteenFiveSixMarked.twenty-four-six
StemEighteen.twenty-five-seven diagonal = EighteenSevenEightMarked.twenty-five-seven
StemEighteen.twenty-six-eight diagonal = EighteenSevenEightMarked.twenty-six-eight
StemEighteen.twenty-seven-nine diagonal = EighteenNineIntegral.twenty-seven-nine
StemEighteen.twenty-eight-ten diagonal = EighteenTenMarked.twenty-eight-ten
StemEighteen.twenty-nine-eleven diagonal = EighteenElevenIntegral.twenty-nine-eleven
StemEighteen.thirty-twelve diagonal = EighteenTwelveMarked.thirty-twelve
StemEighteen.thirty-one-thirteen diagonal = EighteenRimIntegral.thirty-one-thirteen
StemEighteen.thirty-two-fourteen diagonal = EighteenRimIntegral.thirty-two-fourteen
StemEighteen.thirty-three-fifteen diagonal = EighteenRimIntegral.thirty-three-fifteen
StemEighteen.thirty-four-sixteen diagonal = EighteenRimIntegral.thirty-four-sixteen
StemEighteen.thirty-five-seventeen diagonal = EighteenUpperIntegral.thirty-five-seventeen
StemEighteen.thirty-six-eighteen diagonal = EighteenUpperIntegral.thirty-six-eighteen
StemEighteen.thirty-seven-nineteen diagonal = EighteenUpperIntegral.thirty-seven-nineteen
