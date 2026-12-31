{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRimChoices where

-- A choice of the marked binary generator fixes the long axes
-- on S¹³ and S²⁰. Use the integral stable equivalence on S⁹, then
-- suspend. The short axes on S¹³ and S²⁰ require no such choice.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)

private module TwentyThirteenIntegral where
  -- The two eighth-stem axes, a lift of the involution on the
  -- 15σ-line, and a long class arriving from S⁷.
  open import TwentyFourteenBinary using (Long)
  open import TwentyThirteenBinary using (Raised; module Added; ShortAxes)
  open import TwentyCentralFactors using (module OnThirteen)

  module With (b : Raised) (t : Long) where
    private module V = Added.With b t
    open OnThirteen ShortAxes V.exponent V.chart public using (chart; table; binary; three)

open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv)
open import DyadicScale using (doubles)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
open import KappaNuSquare using (X)
open import TwentyNinthFourth using (high; Fourth; order; long)
open import TwentyBinaryChart using (Chart; module P; module M; fourth)
open import TwentyFourteenBinary using (Long)
open import TwentyThirteenBinary using (Raised)
open import TwentyNinthStable using (equivalence)
open import TwentyThirteenSelected using (generator; twice; suspends)
import IndexedSuspensions as I
import TwentyIntegral

import TwentyFourteenIntegral
import TwentyMiddleChoice

raised : Raised
raised = generator , twice , suspends

private
  abstract
    descend : (y : fst X) → Fourth y → Long
    descend y p =
      let v = invEq (fst equivalence) y
          q = subst Fourth (sym (secEq (fst equivalence) y)) p
          t = send {n = 8} (GroupEquiv→GroupHom (invGroupEquiv equivalence)) y (order y p)
      in fst (iterate 28 8 4) v , send {n = 8} (iterate 28 8 4) v t ,
        λ h → long (fst high v) q
          (subst (Period 4 X) (sym (I.Classes.unpack 65 45 _ _ (split 28 8 6 31 v)))
            (send {n = 4} (iterate 34 14 31) _ h))

module With (e : Chart) where
  y = fst P.put (fst (fst (fst e)) M.one)

  axis : Long
  axis = descend y (sym (doubles X 2 y) ∙ fourth e)

  module Lower = TwentyThirteenIntegral.With raised axis
  module Middle = TwentyFourteenIntegral.With axis
  module Upper = TwentyMiddleChoice.With (TwentyIntegral.With.sphere e 0)
  open Lower public using () renaming (chart to thirty-three-thirteen)
  open Middle public using () renaming (chart to thirty-four-fourteen)
  open Upper public using () renaming (chart to forty-twenty)
