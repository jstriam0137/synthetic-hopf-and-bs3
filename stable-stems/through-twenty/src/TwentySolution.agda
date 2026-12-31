{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentySolution where

-- The two possible halves of the marked class form a set. A construction
-- of a half in each tower therefore descends to an actual half, even
-- though the existence and connectedness of the towers are truncated.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΣSndProp)
import ConnectedChoice
open import Cubical.Algebra.Group.Base using (GroupStr)
open import KappaNuSquare using (X; κν²)
open import TwentyChosenHalf using (half)
import TwentyChosenHalf
open import DyadicPowers using (dyadic)
open import StableTower using (T₁₂; exists₁₂)
import StableTowerUniqueness
open import TwentyBinaryChart using (Chart; module M) renaming (module P to Put)
import TwentyConeOrbit
import TwentyConeGenerator
private module G = GroupStr (snd X)

Solution : Type
Solution = Σ[ x ∈ fst X ] dyadic X 1 x ≡ half

abstract
  level : isSet Solution
  level = isSetΣSndProp G.is-set (λ _ → G.is-set _ _)

open ConnectedChoice.Descent exists₁₂ StableTowerUniqueness.step₁₂ level public
  renaming (value to select; computes to select-at)

module Axis (u : Solution) where
  generator : fst X
  generator = fst u

  abstract
    double : dyadic X 1 generator ≡ half
    double = snd u

    fourth : dyadic X 2 generator ≡ κν²
    fourth = cong (dyadic X 1) double ∙ TwentyChosenHalf.double

  private
    module A = TwentyConeGenerator.Chosen generator
      (transport (sym (TwentyConeOrbit.exact generator)) fourth) using (chart; generator)

  abstract
    chart : Chart
    chart = A.chart

    realizes : fst Put.put (fst (fst (fst chart)) M.one) ≡ generator
    realizes = A.generator
