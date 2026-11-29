{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthOutgoingSolution where

-- Candidate derived common gauge chosen against the exact complete
-- target-reader comparison. The prescribed source/native faces and all
-- fixed cap data are unchanged. No production gauge is replaced here.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (true; not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData as Pole
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.CarrierNorthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierPlaneOutgoingFaceData as Plane
import SyntheticGeometry.BS3.Selected.CarrierNorthTargetComparison as Target
import SyntheticGeometry.BS3.Selected.CarrierCommonCapData as Common
import SyntheticGeometry.BS3.Selected.ScalarOutgoingPasting as Scalar
import SyntheticGeometry.BS3.Selected.ScalarOutgoingGaugeSolver as Solver
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Source = Pole.SourceNorth input using (leg-mark)
  module SrcImage = Pole.SourceNorth.Image input using (face)
  module M = Image.Reading input A B e k using (f)
  module I = Induced.Reading input A B e k using (reads)
  module F = Frame.Reading input A B e k
    using (ImageData; module ImageData; equatorial; complete)
  module C = Common.Common input A B e using (reads)
  module D = Scalar.Diagram (cong M.f) (Source.leg-mark true)
    (I.reads S.north) (F.ImageData.outgoing F.equatorial) (C.reads true)
    using (Source; Calibration; Gauge; Face; assemble)

  source : D.Source
  source t j = SrcImage.face t j T.outgoing
  calibration : D.Calibration
  calibration = sym (lUnit (I.reads S.north))
    ∙ cong F.ImageData.outgoing F.complete

  module Solve = Solver.Pasting (cong M.f) (Source.leg-mark true)
    (I.reads S.north) (F.ImageData.outgoing F.equatorial) (C.reads true)
    source calibration using (solve; solve-law)

  target-face = Plane.Reading.original input A B e true
  target-comparison = cong (cong (λ frame → frame T.outgoing))
    (Target.Reading.projection input A B e k)

  face : D.Face
  face = target-face ∙ sym target-comparison
  gauge : D.Gauge
  gauge = Solve.solve face
  law : D.assemble gauge source calibration ≡ face
  law = Solve.solve-law face

  complete-law : D.assemble gauge source calibration ∙ target-comparison ≡ target-face
  complete-law = cong (_∙ target-comparison) law
    ∙ sym (assoc target-face (sym target-comparison) target-comparison)
    ∙ cong (target-face ∙_) (lCancel target-comparison)
    ∙ sym (rUnit target-face)
