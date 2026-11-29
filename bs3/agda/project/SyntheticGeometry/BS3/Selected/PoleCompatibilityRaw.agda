{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.PoleCompatibilityRaw where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCircleRawComposition as Raw
import SyntheticGeometry.BS3.Selected.CarrierReadTotalProjection as Projection
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T

module Motion (input : Signed.Info not) (B : Type₀) (k : B) where
  module At (b : Bool) where
    private
      module R = Raw.Motion input B k b
      module Read = R.Read
    module Whole = Projection.Composition R.D.core R.E.chart
      R.source-frame R.core-frame R.plane-frame R.first R.second R.direct R.complete
    top = cong (cong (λ frame → frame T.top)) R.Raw.actual-projection
    bottom = cong (cong (λ frame → frame T.bottom)) R.Raw.actual-projection

  top : At.top true ≡ At.top false
  top = At.Whole.top true ∙ refl ∙ sym (At.Whole.top false)

  bottom : At.bottom true ≡ At.bottom false
  bottom = At.Whole.bottom true ∙ refl ∙ sym (At.Whole.bottom false)
