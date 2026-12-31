{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenUpperMarked where

-- The compatible C₂ charts on S¹² and S¹³, then the stable basis
-- transported back through the James and Whitehead splittings.
import ChosenEtaSixteen
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import ChosenCharts using (C; _⊕_)
open import EighthClassification using (Klein)
open import SixteenCanonicalLine public using
  (twenty-eight-twelve; twenty-nine-thirteen; compatible; y; nonzero; even; unique; eta-product)
open import SixteenMarked public using (stable; spectrum; module Sphere; module Section)
import SixteenThroughSeventeen

private module Upper = SixteenThroughSeventeen.Given (stable 0)

thirty-fourteen : GroupEquiv (C 2 ⊕ C 24) (π'Gr 29 (S₊∙ 14))
thirty-fourteen = Upper.thirty-fourteen

thirty-one-fifteen : GroupEquiv (C 2 ⊕ Klein) (π'Gr 30 (S₊∙ 15))
thirty-one-fifteen = Upper.thirty-one-fifteen

thirty-two-sixteen : GroupEquiv ((C 2 ⊕ Klein) ⊕ C 2) (π'Gr 31 (S₊∙ 16))
thirty-two-sixteen = ChosenEtaSixteen.Given.thirty-two-sixteen (stable 0)

thirty-three-seventeen : GroupEquiv (C 2 ⊕ Klein) (π'Gr 32 (S₊∙ 17))
thirty-three-seventeen = Upper.thirty-three-seventeen
