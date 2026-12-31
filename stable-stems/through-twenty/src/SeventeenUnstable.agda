{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenUnstable where

-- The marked stable basis lifts to S¹⁷, with W₁₇η as the extra
-- generator. The next lift to S¹⁶ adds W₁₆η².
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Algebra.Group.Morphisms using (isInjective; GroupEquiv)
open import SeventeenRimColumns public using (wη; wη²; E₁₅; E₁₆; E₁₇; double; A₁₅; A₁₆; A₁₇)
open import SeventeenUpperPassage public using
  (Five; Six; first-live; second-live; from-fifteen; rise)
import SeventeenUpperPassage as Passage
import SeventeenMarked as Stable
import SeventeenCritical as Critical

module Upper = Passage.At Critical.double Critical.cancel
module Chart = Upper.Given (Stable.stable 0)
open Upper public using (surjects; kernel; low)
open Chart public using (first-mark; second-mark; suspends; stabilizes; lower; module With)

thirty-four-seventeen : GroupEquiv Five A₁₇
thirty-four-seventeen = Chart.thirty-four-seventeen

thirty-three-sixteen : GroupEquiv Six A₁₆
thirty-three-sixteen = Chart.thirty-three-sixteen

thirty-two-fifteen : isInjective E₁₅ → GroupEquiv Five A₁₅
thirty-two-fifteen = lower
