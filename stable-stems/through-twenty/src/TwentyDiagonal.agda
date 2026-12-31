{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyDiagonal where

-- One stable binary marking supplies all the sphere charts from
-- S⁷ onwards, together with the sphere-spectrum charts.
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import ChosenCharts using (C)
open import KappaNuSquare using (X)
open import TwentyBinaryChart using (Chart)
import TwentyOrientation
import TwentyIntegral
import TwentySevenStability
import TwentyTenthIntegral
import TwentyChosenEleven
import TwentyChosenTwelve
import TwentyRimChoices
import TwentyFifteenIntegral as F
import TwentyRimIntegral
import TwentyUpperIntegral

module With (e : Chart) where
  open TwentyIntegral.With e public using (sphere; section; axes; involution; binary; cubic)
  open TwentySevenStability.With e public using
    (twenty-seven-seven; twenty-eight-eight; twenty-nine-nine; suspend-seven; suspend-eight)
  open TwentyTenthIntegral.With (sphere 24) public using () renaming (ten to thirty-ten)
  open TwentyChosenEleven.With (sphere 24) public using () renaming (chart to thirty-one-eleven)
  open TwentyChosenTwelve.With (sphere 24) public using () renaming (chart to thirty-two-twelve)
  open TwentyRimChoices.With e public using
    (thirty-three-thirteen; thirty-four-fourteen; forty-twenty)

  thirty-five-fifteen = compGroupEquiv (sphere 0) (invGroupEquiv F.fifteen-equiv)
  thirty-six-sixteen = compGroupEquiv (sphere 0) (invGroupEquiv F.sixteen-equiv)
  thirty-seven-seventeen = compGroupEquiv (sphere 0) (invGroupEquiv F.seventeen-equiv)

  open TwentyRimIntegral.With (sphere 0) public using () renaming (chart to thirty-eight-eighteen)
  open TwentyUpperIntegral.With (sphere 0) public using ()
    renaming (lower-chart to thirty-nine-nineteen; upper-chart to forty-one-twenty-one)

module From (e : GroupEquiv (C 24) X) = With (TwentyOrientation.From.chart e)
