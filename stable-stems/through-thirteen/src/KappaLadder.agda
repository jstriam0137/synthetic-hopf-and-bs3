{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaLadder where

-- The three adjacent squares of the four-cell complex. Each
-- calculation uses only the projection of the next attaching map,
-- so no choice of nullhomotopies affects the result.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
import ShuffleCohomology as Gap
open import ConeSquareTransfer using (Detects)
open import LadderPair using (module Ladder)
open import EpsilonNu using (ν₂₆)
open import KappaAlignedTests using (η₃₀)
import KappaAlignedTests as Test
import ShuffleProjection
import FourfoldFactor
open import HigherStems.ScalarComposition using (degree)
open import SuspensionComposition using (raise)
open import LowProducts using (η)
open import EpsilonBracket using (Representative; module On)

module For (w : Representative) where
  module F = On.Four w
  module At (p : F.Outer.LeftNull) (q : F.Outer.RightNull) (r : F.Inner.RightNull)
    (s : F.Outer.representative p q ≡ const∙ _ _) (t : F.Inner.representative q r ≡ const∙ _ _) where
    private
      b = raise 17 9 8 (fst w)
      module U = FourfoldFactor.For b ν₂₆ (η 26) (degree 29 2) p q r
      module A = U.At s t
      module P = ShuffleProjection.For b ν₂₆ (η 26) p q
    open Ladder ν₂₆ η₃₀ Gap.double Gap.even Test.four Test.second Test.one
      U.J P.projects A.a A.projects (Gap.For.thirty-two ν₂₆)
      (Gap.Next.kill ν₂₆ U.J A.a (cong fst A.projects)) public using (Y; four; two; one)
