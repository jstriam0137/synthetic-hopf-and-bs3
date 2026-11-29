{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierEndpointSolutions where

-- Choose only the derived endpoint calibration proofs by inverting the
-- exact scalar common-image pasting. Every source/native mark and the
-- fixed plane normalizer face is retained as prescribed geometric data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (true; false; not)
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData as Pole
import SyntheticGeometry.BS3.Selected.CarrierCircleFixedSteps as Steps
import SyntheticGeometry.BS3.Selected.CarrierCommonCaps as Common
import SyntheticGeometry.BS3.Selected.CarrierPoleImage as NativePole
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.ScalarPastingSolver as Solver

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Source = Panel.Motion input using (north-mark; south-mark)
  module M = Image.Reading input A B e k using (f; module At)
  module At = M.At using (north; south)
  module I = Induced.Reading input A B e k using (reads)
  module Core = Pole.SourceNorth input using (core; leg-mark; module C; module Image)
  module C = Core.C using (north-mark; south-mark)
  module SourceFace = Core.Image using (face)
  module Gauge = Steps.Reading input A B e k using (core-gauge; plane-gauge)
  module Target = Common.Common input A B e using (reads)
  module Native = NativePole.Global input B
    using (leg-mark; north-gauge; south-gauge; module P; module N)
  module Plane = Native.P using (plane)
  module Normal = Native.N using (north; south)
  module L = U.Longitude A B e using (read2; edge)

  fixed-north = cong (cong L.read2) Normal.north ∙ L.edge (J.inl true)
  fixed-south = cong (cong L.read2) Normal.south ∙ L.edge (J.inl false)

  module FixedNorth = Solver.Pasting (cong L.read2)
    (cong (cong Plane.plane) C.north-mark) Normal.north
    (Native.leg-mark true) (L.edge (J.inl true)) fixed-north (Target.reads true)
    Native.north-gauge (Gauge.plane-gauge true)
  module FixedSouth = Solver.Pasting (cong L.read2)
    (cong (cong Plane.plane) C.south-mark) Normal.south
    (Native.leg-mark false) (L.edge (J.inl false)) fixed-south (Target.reads false)
    Native.south-gauge (Gauge.plane-gauge false)

  module North = Solver.Pasting (cong M.f)
    (cong (cong Core.core) C.north-mark) Source.north-mark
    (Core.leg-mark true) (I.reads S.north) (At.north S.north) (Target.reads true)
    (λ t j → SourceFace.face t j T.top) (Gauge.core-gauge true)

  north-face : North.Face
  north-face = FixedNorth.paste (refl ∙ lUnit fixed-north)

  north : cong (cong M.f) Source.north-mark ∙ I.reads S.north
    ≡ At.north S.north
  north = North.solve north-face

  north-law : North.assemble north ≡ north-face
  north-law = North.solve-law north-face

  module South = Solver.Pasting (cong M.f)
    (cong (cong Core.core) C.south-mark) Source.south-mark
    (Core.leg-mark false) (I.reads S.south) (At.south S.north) (Target.reads false)
    (λ t j → SourceFace.face t j T.bottom) (Gauge.core-gauge false)

  south-face : South.Face
  south-face = FixedSouth.paste (refl ∙ lUnit fixed-south)

  south : cong (cong M.f) Source.south-mark ∙ I.reads S.south
    ≡ At.south S.south
  south = South.solve south-face

  south-law : South.assemble south ≡ south-face
  south-law = South.solve-law south-face
