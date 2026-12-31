{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module VerifyFifteen where

-- The binary generators come from ρ and ηκ. For the odd parts,
-- FifteenComplete suspends two specified classes from S³.

open import Summary using (StemFifteen)
import FifteenComplete

diagonal : StemFifteen
StemFifteen.stable diagonal = FifteenComplete.fifteenth-stem
StemFifteen.seventeen-two diagonal = FifteenComplete.seventeen-two
StemFifteen.eighteen-three diagonal = FifteenComplete.eighteen-three
StemFifteen.nineteen-four diagonal = FifteenComplete.nineteen-four
StemFifteen.twenty-five diagonal = FifteenComplete.twenty-five
StemFifteen.twenty-one-six diagonal = FifteenComplete.twenty-one-six
StemFifteen.twenty-two-seven diagonal = FifteenComplete.twenty-two-seven
StemFifteen.twenty-three-eight diagonal = FifteenComplete.twenty-three-eight
StemFifteen.twenty-four-nine diagonal = FifteenComplete.twenty-four-nine
StemFifteen.twenty-five-ten diagonal = FifteenComplete.twenty-five-ten
StemFifteen.twenty-six-eleven diagonal = FifteenComplete.twenty-six-eleven
StemFifteen.twenty-seven-twelve diagonal = FifteenComplete.twenty-seven-twelve
StemFifteen.twenty-eight-thirteen diagonal = FifteenComplete.twenty-eight-thirteen
StemFifteen.twenty-nine-fourteen diagonal = FifteenComplete.twenty-nine-fourteen
StemFifteen.thirty-fifteen diagonal = FifteenComplete.thirty-fifteen
StemFifteen.thirty-one-sixteen diagonal = FifteenComplete.thirty-one-sixteen
