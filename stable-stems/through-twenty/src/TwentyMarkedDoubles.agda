{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyMarkedDoubles where

-- The coordinates of a double, and the precise choices for a
-- compatible generator of the stable group.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import DyadicPowers using (module Op)
open import KappaNuSquare using (X; κν²; period; nonzero)
open import TwentyIntegral using (merely-cyclic)
import TwentyOddTernary
import TwentyConeOrbit
import TwentyConeGenerator
import CyclicTwentyFour

private
  module O = TwentyOddTernary.Sphere 24
  module A = GroupStr (snd X)
module D = CyclicTwentyFour.At O.comm (merely-cyclic 24) κν² period nonzero
open D public using (twice; onto; module Involutions)

module From (h : fst X) (p : Op.twice X h ≡ κν²) where
  module M = D.Half h p
  open M public using (module Four; Root; two; exists; origin; other; fourth)
  private module T = M.With O.chart
  open T public using (chart)
  abstract
    marked : fst (fst (fst chart) fone) ≡ h A.· O.generator
    marked = T.marked ∙ cong (h A.·_) O.marked

  module At (x : Root) where
    bracket : TwentyConeGenerator.Bracket (fst x)
    bracket = transport (sym (TwentyConeOrbit.exact (fst x))) (fourth x)
    open TwentyConeGenerator.Chosen (fst x) bracket public using (generator)
      renaming (chart to binary)
