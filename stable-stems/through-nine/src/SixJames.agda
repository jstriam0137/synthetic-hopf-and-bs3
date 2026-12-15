{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SixJames where

-- The ordered-pair map reads the integral cup on pairs of letters.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as PT
open import SixRestriction using (encode; one; u; letter)
import JamesCupLift

private module Cup = JamesCupLift.At 3
open Cup public using (James)

Agreement : James → Type₀
Agreement = Cup.Agreement encode u

abstract
  extension : PT.∥ Σ[ h ∈ James ] Agreement h ∥₁
  extension = Cup.extension encode one u letter
