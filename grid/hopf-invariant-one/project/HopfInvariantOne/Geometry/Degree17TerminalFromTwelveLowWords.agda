{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17TerminalFromTwelveLowWords where
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree16UniversalDescent as D
import HopfInvariantOne.Geometry.DyadicSpanReflection as Span
import HopfInvariantOne.Geometry.Degree16TwelveDyadicTerms as Twelve
import HopfInvariantOne.Geometry.Degree17ThirdFromDegree32 as Bridge
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRelationStage as Eight
import HopfInvariantOne.Geometry.Degree17ThirdFromUniversalSquares as T

-- The only generation hypothesis in this realization concerns the specified
-- twelve actual degree-32 classes on K(F₂,16).
module Low = Twelve.At (Span.shiftBy 16 (D.M 16)) (D.root 16) using (Covers; read; value; suffices)
module At (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.Next.R.RealizationData r) where
  abstract
    from-twelve : Low.Covers → PT.∥ T.At.Terminal r s ∥₁
    from-twelve span = Bridge.At.terminal r s (Low.suffices span)
