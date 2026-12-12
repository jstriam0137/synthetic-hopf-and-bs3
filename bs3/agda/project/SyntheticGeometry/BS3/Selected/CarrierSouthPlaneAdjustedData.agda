{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthPlaneAdjustedData where

-- The fixed plane/read2 normalizer over the same common circle reading.
-- The original complete plane reader and native unit path are explicit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (true; false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData as Pole
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneDiagram as Diagram
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneLaw as Law
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.CarrierCircleFixedSteps as Steps
import SyntheticGeometry.BS3.Selected.CarrierCommonCaps as Caps
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
open import SyntheticGeometry.BS3.Selected.ProfileAssemblyQuad using (edge-path)
import SyntheticGeometry.BS3.Selected.SquareRebaseImageComposition as Compose

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module I = Pole.Native.Image input B false using (source; target; before; after; face)
  module D = Diagram.Reading input A B e
    using (circle-raw; plane-raw; first-reading; target-fixed; after)
  module R = Diagram.Reading.Reader input A B e using (target; raw)
  module Plane = Native.Reading.P.P input A B e using (plane)
  module L = Native.Reading.L input A B e using (read2)
  module C = Caps.Common input A B e using (reads)

  before : T.map (L.read2 ∘ Plane.plane) (I.source i0) ≡ T.map L.read2 (I.target i0)
  before = T.chain Plane.plane L.read2 I.before refl
  after : T.map (L.read2 ∘ Plane.plane) (I.source i1) ≡ D.target-fixed
  after = T.chain Plane.plane L.read2 I.after D.after
  common : T.map (L.read2 ∘ Plane.plane) (I.source i1) ≡ D.target-fixed
  common = edge-path (C.reads true) (C.reads false) (C.reads false) (C.reads true)
  gauge : after ≡ common
  gauge t j T.top = Steps.Reading.plane-gauge input A B e k true t j
  gauge t j T.bottom = Steps.Reading.plane-gauge input A B e k false t j
  gauge t j T.outgoing = Steps.Reading.plane-gauge input A B e k false t j
  gauge t j T.incoming = Steps.Reading.plane-gauge input A B e k true t j
  reading : T.read (L.read2 ∘ Plane.plane) before D.circle-raw ≡ R.raw
  reading = sym (T.sequential Plane.plane L.read2
      {x = I.source i0} {y = I.target i0} {w = R.target i0}
      I.before refl D.circle-raw)
    ∙ cong (T.read L.read2 {u = I.target i0} {v = R.target i0} refl)
        D.first-reading ∙ transportRefl R.raw
  module Frames = T.TwoMaps Plane.plane L.read2
    {x = I.source i0} {x′ = I.source i1}
    {y = I.target i0} {y′ = I.target i1}
    {z = R.target i0} {z′ = R.target i1}
    I.source I.target R.target
    I.before I.after refl D.after I.face (refl ∙ lUnit R.target) using (pasted)
  module Image = Compose.Diagram.Common Plane.plane L.read2
    {x = I.source i0} {x′ = I.source i1}
    {y = I.target i0} {y′ = I.target i1}
    {z = R.target i0} {z′ = R.target i1}
    I.source I.target R.target I.before I.after refl D.after
    I.face (refl ∙ lUnit R.target) D.circle-raw D.plane-raw R.raw
    D.first-reading (transportRefl R.raw) common gauge (Law.cell input A B e)
    using (face; adjustment; original; image; comparison)
