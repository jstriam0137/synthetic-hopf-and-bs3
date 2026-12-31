{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenLetterComparison where

-- The ordered-pair map kills the suspension unit. Its quadratic
-- integral class is determined by the two-letter cup calculation.
open import TenLetterRestriction using (encode; one; u; letter)
import SphericalJamesCup

open SphericalJamesCup.At 8 encode one u letter public
  using (James; Agreement; compare; selected; extension)
