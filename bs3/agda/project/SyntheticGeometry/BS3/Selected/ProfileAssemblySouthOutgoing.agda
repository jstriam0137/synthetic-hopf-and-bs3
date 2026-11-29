{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblySouthOutgoing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthOutgoingSolution as Solver
import SyntheticGeometry.BS3.Selected.CarrierCommonSolvedBinding as Solved
import SyntheticGeometry.BS3.Selected.CarrierCircleFixedSteps as Steps
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreAdjustedData as Core
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneAdjustedData as Plane
import SyntheticGeometry.BS3.Selected.CarrierPlaneOutgoingFaceBinding as Native
import SyntheticGeometry.BS3.Selected.CarrierSouthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierSouthExplicitImageRoute as Route
import SyntheticGeometry.BS3.Selected.CarrierSouthTargetComparison as Target
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module S = Solver.Reading input A B e k
    using (source; calibration; gauge; complete-law; target-comparison; module D)
  module D = S.D using (assemble)
  d = Frame.Reading.equatorial input A B e k
  c = Route.Reading.calibration input A B e k
  actual = cong (cong (λ frame → frame T.outgoing)) (Core.Reading.At.Image.face input A B e k d c)
  fixed = cong (cong (λ frame → frame T.outgoing)) (Plane.Reading.Image.face input A B e k)

  binding : actual ≡ D.assemble (Steps.Reading.core-gauge input A B e k false) S.source S.calibration
  binding = refl

  outgoing : actual ∙ S.target-comparison ≡ fixed
  outgoing = cong (_∙ S.target-comparison)
      (binding ∙ cong (λ g → D.assemble g S.source S.calibration)
        (Solved.Reading.south input A B e k))
    ∙ S.complete-law ∙ sym (Native.Reading.south input A B e k)
