{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module VerifyFourteen where

-- The Hopf invariant of κ₇ picks out the second binary direction.
-- FourteenSelected transports the two marked elements along the diagonal.

open import Summary using (StemFourteen)
import FourteenSelected

diagonal : StemFourteen
StemFourteen.stable diagonal = FourteenSelected.fourteenth-stem
StemFourteen.sixteen-two diagonal = FourteenSelected.sixteen-two
StemFourteen.seventeen-three diagonal = FourteenSelected.seventeen-three
StemFourteen.eighteen-four diagonal = FourteenSelected.eighteen-four
StemFourteen.nineteen-five diagonal = FourteenSelected.nineteen-five
StemFourteen.twenty-six diagonal = FourteenSelected.twenty-six
StemFourteen.twenty-one-seven diagonal = FourteenSelected.twenty-one-seven
StemFourteen.twenty-two-eight diagonal = FourteenSelected.twenty-two-eight
StemFourteen.twenty-three-nine diagonal = FourteenSelected.twenty-three-nine
StemFourteen.twenty-four-ten diagonal = FourteenSelected.twenty-four-ten
StemFourteen.twenty-five-eleven diagonal = FourteenSelected.twenty-five-eleven
StemFourteen.twenty-six-twelve diagonal = FourteenSelected.twenty-six-twelve
StemFourteen.twenty-seven-thirteen diagonal = FourteenSelected.twenty-seven-thirteen
StemFourteen.twenty-eight-fourteen diagonal = FourteenSelected.twenty-eight-fourteen
StemFourteen.twenty-nine-fifteen diagonal = FourteenSelected.twenty-nine-fifteen
