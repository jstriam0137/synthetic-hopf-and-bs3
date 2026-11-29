{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblySouthCommonImageRoute where

-- The actual hemisphere image route, with its chosen transported
-- calibration, factors through the exact common circle reading.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthImageRoute as Original
import SyntheticGeometry.BS3.Selected.CarrierSouthExplicitImageRoute as Explicit
import SyntheticGeometry.BS3.Selected.CarrierSouthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierSouthFixedReaderImage as Reader
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreCommon as Common
import SyntheticGeometry.BS3.Selected.PathImageDiagram as P

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module R = Original.Reading input A B e k using (start; finish; route)
  module X = Explicit.Reading input A B e k using (calibration; comparison)
  module F = Frame.Reading input A B e k using (equatorial)

  data′ : P.Pasting
  data′ = Common.Reading.At.data′ input A B e k F.equatorial X.calibration
  source : R.start ≡ P.Pasting.sequential data′ i0
  source = sym (cong (P.Pasting.send data′) (P.Pasting.first′ data′))
  core = Common.Reading.core input A B e k
  prefix : R.start ≡ Common.Reading.common input A B e k
  prefix = source ∙ core
  direct : Common.Reading.common input A B e k ≡ R.finish
  direct = Common.Reading.At.direct input A B e k F.equatorial X.calibration
  comparison : R.route ≡ prefix ∙ direct
  comparison = X.comparison
    ∙ sym (Reader.Reading.exact input A B e k F.equatorial X.calibration)
    ∙ Common.Reading.At.comparison input A B e k F.equatorial X.calibration
    ∙ assoc source core direct
