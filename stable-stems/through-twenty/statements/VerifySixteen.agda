{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module VerifySixteen where

-- The stable pair consists of a Toda value and the surviving
-- filtration-seven class. The S² entry comes from π₁₈(S³) by Hopf.

open import Summary using (StemSixteen)
import FifteenLowMarked
import SixteenLowCharts
import SixteenSelectedSection
import SixteenSelectedCharts
import SixteenMiddle
import SixteenEleven
import SixteenCanonicalLine
import SixteenUpperMarked
import SixteenMarked

diagonal : StemSixteen
StemSixteen.stable diagonal = SixteenMarked.stable
StemSixteen.eighteen-two diagonal = FifteenLowMarked.eighteen-two
StemSixteen.nineteen-three diagonal = SixteenLowCharts.nineteen-three
StemSixteen.twenty-four diagonal = SixteenLowCharts.twenty-four
StemSixteen.twenty-one-five diagonal = SixteenLowCharts.twenty-one-five
StemSixteen.twenty-two-six diagonal = SixteenSelectedSection.twenty-two-six
StemSixteen.twenty-three-seven diagonal = SixteenSelectedCharts.twenty-three-seven
StemSixteen.twenty-four-eight diagonal = SixteenSelectedCharts.twenty-four-eight
StemSixteen.twenty-five-nine diagonal = SixteenMiddle.twenty-five-nine
StemSixteen.twenty-six-ten diagonal = SixteenMiddle.twenty-six-ten
StemSixteen.twenty-seven-eleven diagonal = SixteenEleven.twenty-seven-eleven
StemSixteen.twenty-eight-twelve diagonal = SixteenCanonicalLine.twenty-eight-twelve
StemSixteen.twenty-nine-thirteen diagonal = SixteenCanonicalLine.twenty-nine-thirteen
StemSixteen.thirty-fourteen diagonal = SixteenUpperMarked.thirty-fourteen
StemSixteen.thirty-one-fifteen diagonal = SixteenUpperMarked.thirty-one-fifteen
StemSixteen.thirty-two-sixteen diagonal = SixteenUpperMarked.thirty-two-sixteen
StemSixteen.thirty-three-seventeen diagonal = SixteenUpperMarked.thirty-three-seventeen
