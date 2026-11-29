{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthExplicitImageRoute where

-- The actual equatorial residual with both calibration transports
-- expanded along the original complete frame path.  This is an equality
-- of the chosen residual paths, not only their endpoint gauge values.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthImageRoute as Image
import SyntheticGeometry.BS3.Selected.CarrierSouthCalibrationTransport as Transport

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module R = Image.Reading input A B e k
    using (start; finish; route; inner; module Q; module F; module U)
  module Q = R.Q using (Calibration; actual-calibration; equatorial-calibration)
  module F = R.F using (ImageData; module ImageData; complete; equatorial)
  module U = R.U using (south-tail)
  module T = Transport.Reading input A B e k using (paired)

  calibration : Q.Calibration F.equatorial
  calibration =
    (Q.actual-calibration .fst ∙ cong F.ImageData.outgoing F.complete) ,
    (Q.actual-calibration .snd ∙ cong F.ImageData.incoming F.complete)

  route : R.start ≡ R.finish
  route = U.south-tail ∙ R.inner F.equatorial calibration

  comparison : R.route ≡ route
  comparison = cong (λ c → U.south-tail ∙ R.inner F.equatorial c) T.paired
