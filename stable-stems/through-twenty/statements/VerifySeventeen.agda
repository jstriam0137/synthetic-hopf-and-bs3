{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module VerifySeventeen where

-- SeventeenMarked orders the four stable generators by filtration.
-- The Hopf fibration supplies the S² entry from the preceding diagonal.

open import Summary using (StemSeventeen)
import SixteenLowCharts
import SeventeenLowMarked
import SeventeenFifthMarked
import SeventeenSix
import SeventeenSeven
import SeventeenNine
import SeventeenTen
import SeventeenEleven
import SeventeenTwelve
import SeventeenDescent
import SeventeenUnstable
import EighteenCoordinates
import SeventeenMarked

diagonal : StemSeventeen
StemSeventeen.stable diagonal = SeventeenMarked.stable
StemSeventeen.nineteen-two diagonal = SixteenLowCharts.nineteen-two
StemSeventeen.twenty-three diagonal = SeventeenLowMarked.twenty-three
StemSeventeen.twenty-one-four diagonal = SeventeenLowMarked.twenty-one-four
StemSeventeen.twenty-two-five diagonal = SeventeenFifthMarked.twenty-two-five
StemSeventeen.twenty-three-six diagonal = SeventeenSix.twenty-three-six
StemSeventeen.twenty-four-seven diagonal = SeventeenSeven.twenty-four-seven
StemSeventeen.twenty-five-eight diagonal = SeventeenSeven.twenty-five-eight
StemSeventeen.twenty-six-nine diagonal = SeventeenNine.twenty-six-nine
StemSeventeen.twenty-seven-ten diagonal = SeventeenTen.twenty-seven-ten
StemSeventeen.twenty-eight-eleven diagonal = SeventeenEleven.twenty-eight-eleven
StemSeventeen.twenty-nine-twelve diagonal = SeventeenTwelve.twenty-nine-twelve
StemSeventeen.thirty-thirteen diagonal = SeventeenDescent.thirty-thirteen
StemSeventeen.thirty-one-fourteen diagonal = SeventeenDescent.thirty-one-fourteen
StemSeventeen.thirty-two-fifteen diagonal = SeventeenDescent.thirty-two-fifteen
StemSeventeen.thirty-three-sixteen diagonal = SeventeenUnstable.thirty-three-sixteen
StemSeventeen.thirty-four-seventeen diagonal = SeventeenUnstable.thirty-four-seventeen
StemSeventeen.thirty-five-eighteen diagonal = EighteenCoordinates.thirty-five-eighteen
