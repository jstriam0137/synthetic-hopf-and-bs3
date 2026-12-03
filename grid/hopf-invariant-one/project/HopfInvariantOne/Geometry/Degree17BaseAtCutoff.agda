{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17BaseAtCutoff where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRealized as Eight
import HopfInvariantOne.Geometry.Degree17EightRelationStage as Real
import HopfInvariantOne.Geometry.Degree17DetectedWindowFromTwelve as Window
import HopfInvariantOne.Geometry.Degree17TerminalFromTwelveLowWords as Low
import HopfInvariantOne.Geometry.Degree17EightNamedHit as Named
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as One
import HopfInvariantOne.Geometry.FiniteEMTower as EM

module At (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.E.Realization r)
  (o : Window.At.Terminal r s) where
  private
    module P = Real.At.Next.R.Chosen r s using (module S)
    module E = EM.Stage {X = P.S.next} {L = One.coordinates} (o .fst) using (next)
  module N = Named.At.Terminal.Tail r s (o .fst) (o .snd) {U = E.next} (idfun∙ E.next)
    using (Witness; from-sphere; module Detected)
  module On (hs : HSpace (S₊∙ 7)) where
    private module W = Window.At.On.Sphere r s hs o using (Result; module Fields)
    abstract
      identify : W.Result → PT.∥ N.Witness ∥₁
      identify z = N.from-sphere (W.Fields.factor z) (W.Fields.detected z) (W.Fields.projects-zero z)

Result = Σ[ r ∈ Five.At.Stage.R.RealizationData 59 ] Σ[ s ∈ Eight.At.E.Realization r ]
  Σ[ o ∈ Window.At.Terminal r s ] At.N.Witness r s o
module Comparison (result : Result) where
  private
    r = result .fst
    s = result .snd .fst
    o = result .snd .snd .fst
  open At.N.Detected r s o PT.∣ result .snd .snd .snd ∣₁ public
    using (source; target; differential; base; geometric-h₄-value)
abstract
  finite-base : (hs : HSpace (S₊∙ 7)) → Low.Low.Covers → PT.∥ Result ∥₁
  finite-base hs spans = PT.rec PT.squash₁ identify-window (Window.from-twelve hs spans)
    where
    identify-window : Window.Result hs → PT.∥ Result ∥₁
    identify-window (r , s , o , z) = PT.map (λ hit → r , s , o , hit) (At.On.identify r s o hs z)
