{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.IncomingTargetNorth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthIncomingBridge as CoreBridge
import SyntheticGeometry.BS3.Selected.CarrierNorthIncomingEquatorBridge as Equator
import SyntheticGeometry.BS3.Selected.CarrierNorthIncomingSourceBridge as Source
import SyntheticGeometry.BS3.Selected.CarrierPlaneIncomingBridge as PlaneBridge
import SyntheticGeometry.BS3.Selected.CarrierCircleFixedSteps as Gauges
import SyntheticGeometry.BS3.Selected.CarrierNorthTargetComparison as Target
import SyntheticGeometry.BS3.Selected.CarrierSouthOutgoingSolution as Opposite
import SyntheticGeometry.BS3.Selected.CarrierNorthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierNorthExplicitImageRoute as Explicit
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreAdjustedData as Core
import SyntheticGeometry.BS3.Selected.CarrierNorthPlaneAdjustedData as Plane
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
open import SyntheticGeometry.BS3.Selected.Circle using (Real)

module Reading (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) where
  module C = CoreBridge.Reading input B e k
  module P = PlaneBridge.Reading input Real B e k true
  module G = Gauges.Reading input Real B e k using (core-gauge; plane-gauge)
  module CI = C.At.Read (G.core-gauge false)
  module PI = P.At.Read (G.plane-gauge false)
  module O = Opposite.Reading input Real B e k using (target-comparison; complete-law)
  module H = Target.Reading input Real B e k using (projection)
  module S = Source.Reading input B e k using (normalized; comparison)
  module E = Equator.Reading input B e k using (comparison)

  inH = cong (cong (λ frame → frame T.incoming)) H.projection
  outH = O.target-comparison
  Bridge : Type₀
  Bridge = S.normalized ∙ inH ≡ cong C.Bridge.whisker outH ∙ P.bridge

  private
    d = Frame.Reading.equatorial input Real B e k
    c = Explicit.Reading.calibration input Real B e k
  module X = Core.Reading.At.Image input Real B e k d c using (face)
  module Y = Plane.Reading.Image input Real B e k using (face)

  incoming : Bridge → cong (cong (λ frame → frame T.incoming)) X.face ∙ inH
                     ≡ cong (cong (λ frame → frame T.incoming)) Y.face
  incoming h = cong (_∙ inH) CI.factor
    ∙ C.Bridge.finish CI.outgoing PI.outgoing C.bridge P.bridge outH inH
       O.complete-law (cong (_∙ inH) (E.comparison ∙ S.comparison) ∙ h)
    ∙ PI.readback
