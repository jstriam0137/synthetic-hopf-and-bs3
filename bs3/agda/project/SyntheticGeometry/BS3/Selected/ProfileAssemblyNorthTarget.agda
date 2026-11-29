{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblyNorthTarget where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreAdjustedData as Core
import SyntheticGeometry.BS3.Selected.CarrierNorthPlaneAdjustedData as Plane
import SyntheticGeometry.BS3.Selected.CarrierNorthPlaneLaw as Law
import SyntheticGeometry.BS3.Selected.CarrierNorthTargetComparison as Target
import SyntheticGeometry.BS3.Selected.CarrierNorthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierNorthExplicitImageRoute as Explicit
import SyntheticGeometry.BS3.Selected.DependentReadingDataPath as Path
import SyntheticGeometry.BS3.Selected.ProfileAssemblyImage as Image
import SyntheticGeometry.BS3.Selected.ProfileAssemblyQuad as Q
import SyntheticGeometry.BS3.Selected.ProfileAssemblyNorthCoordinates as Coord

module At (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module C = Core.Reading input A B e k using (before; common; reading)
  module P = Plane.Reading input A B e k using (before; common; reading)
  module CI = Core.Reading.I input A B e k using (source)
  module PI = Plane.Reading.I input A B e k using (source)
  module CD = Core.Reading.D input A B e k using (circle-raw)
  module PD = Plane.Reading.D input A B e k using (circle-raw)
  module CF = Core.Reading.F input A B e k using (module ImageData)
  module CB = Core.Reading.Base input A B e k using (target)
  module PR = Plane.Reading.R input A B e k using (target)
  module H = Target.Reading input A B e k using (core; plane; comparison; projection; module S)

  d = Frame.Reading.equatorial input A B e k
  c = Explicit.Reading.calibration input A B e k
  module X = Core.Reading.At.Image input A B e k d c using (face; image)
  module Y = Plane.Reading.Image input A B e k using (face; image)
  module CS = Image.Source
    (Core.Reading.M.f input A B e k ∘ Core.Reading.Source.core input A B e k)
    CI.source C.common CD.circle-raw
  module PS = Image.Source
    (Plane.Reading.L.read2 input A B e k ∘ Plane.Reading.Plane.plane input A B e k)
    PI.source P.common PD.circle-raw
  module CT = CS.Ending C.before (CB.target d) C.reading (CF.ImageData.cell d)
  module PT = PS.Ending P.before PR.target P.reading (Law.cell input A B e)

  module Coordinates = Coord.At input A B e k using (Face; module Parts; based)
  open Coordinates public using (Face; module Parts)
  images : Face → X.image ≡ Y.image
  images h = CT.factor X.face ∙ cong (CS.prefix ∙_) (Coordinates.based h) ∙ sym (PT.factor Y.face)
