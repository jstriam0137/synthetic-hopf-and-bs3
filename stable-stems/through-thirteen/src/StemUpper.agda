{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module StemUpper where

-- Unconditional upper bounds and desuspensions. The final marked
-- equivalence in FourteenthCriterion still has two hypotheses.
open import StemObstruction public
open import FourteenthUpper public using
  (from-five; descend-six; six-from-five; triples-from-five; residues-from-five)
import FourteenthJamesImage
import FourteenthCriterion
