{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17DetectedWindowFromTwelve where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Data.Fin.Base using (fzero)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRelationStage as Eight
import HopfInvariantOne.Geometry.Degree17ThirdFromUniversalSquares as Third
import HopfInvariantOne.Geometry.Degree17TerminalFromTwelveLowWords as Low
import HopfInvariantOne.Geometry.Degree17EightDetectedDouble as Detect

module At (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.Next.R.RealizationData r) where
  Terminal = Third.At.Terminal r s
  module On (hs : HSpace (S₊∙ 7)) (o : Terminal) where
    module Sphere = Detect.At.Chosen.With hs r s ST.∣ o .fst fzero ∣₂ (o .snd fzero)
      using (Result; module Fields; exists)
  module Given (hs : HSpace (S₊∙ 7)) where
    Result = Σ[ o ∈ Terminal ] On.Sphere.Result hs o
    abstract
      with-terminal : PT.∥ Terminal ∥₁ → PT.∥ Result ∥₁
      with-terminal = PT.rec PT.squash₁ (λ o → PT.map (λ z → o , z) (On.Sphere.exists hs o))

Result : HSpace (S₊∙ 7) → Type₀
Result hs = Σ[ r ∈ Five.At.Stage.R.RealizationData 59 ] Σ[ s ∈ Eight.At.Next.R.RealizationData r ] At.Given.Result r s hs
abstract
  from-twelve : (hs : HSpace (S₊∙ 7)) → Low.Low.Covers → PT.∥ Result hs ∥₁
  from-twelve hs covers = PT.rec PT.squash₁ (λ r → PT.rec PT.squash₁
    (λ s → PT.map (λ witness → r , s , witness) (At.Given.with-terminal r s hs (Low.At.from-twelve r s covers))) (Eight.At.exists r))
    (Five.At.finite-stage 59)
