{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module VerifyClassification where

-- A closed certificate for every positive-dimensional sphere, through stem 20.
open import Cubical.Foundations.Prelude using (fst; _≡_; refl)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Unit public using (tt)
open import SphereClassification
import TwentyExplicit
import VerifyThroughThirteen
import VerifyFourteen
import VerifyFifteen
import VerifySixteen
import VerifySeventeen
import VerifyEighteen
import VerifyNineteen
import VerifyTwenty

diagonals : Diagonals
Diagonals.stable diagonals = VerifyThroughThirteen.stable
Diagonals.unstable diagonals = VerifyThroughThirteen.unstable
Diagonals.fourteen diagonals = VerifyFourteen.diagonal
Diagonals.fifteen diagonals = VerifyFifteen.diagonal
Diagonals.sixteen diagonals = VerifySixteen.diagonal
Diagonals.seventeen diagonals = VerifySeventeen.diagonal
Diagonals.eighteen diagonals = VerifyEighteen.diagonal
Diagonals.nineteen diagonals = VerifyNineteen.diagonal
Diagonals.twenty diagonals = VerifyTwenty.diagonal

open From diagonals public using (classify; certificate; stable; sphereEquiv; stableEquiv)

-- The uniform table retains the chosen generator at π₆₆(S⁴⁶).
twenty-at-one : fst (fst (stableEquiv 20 24)) fone ≡ TwentyExplicit.generator
twenty-at-one = refl
