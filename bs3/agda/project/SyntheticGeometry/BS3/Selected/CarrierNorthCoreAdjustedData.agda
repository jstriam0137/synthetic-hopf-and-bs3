{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthCoreAdjustedData where

-- The literal composite core normalizer with its final gauge moved to
-- the common circle reading. Its complete face and raw reading remain
-- explicit for comparison with the native plane route.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData as Pole
import SyntheticGeometry.BS3.Selected.CarrierNorthFixedReaderImage as Reader
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreDiagram as Diagram
import SyntheticGeometry.BS3.Selected.CarrierCircleFixedSteps as Steps
import SyntheticGeometry.BS3.Selected.CarrierCommonCaps as Caps
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
open import SyntheticGeometry.BS3.Selected.ProfileAssemblyQuad using (edge-path)
import SyntheticGeometry.BS3.Selected.SquareRebaseImageComposition as Compose

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Source = Pole.SourceNorth input using (core)
  module I = Pole.SourceNorth.Image input using (source; target; before; after; face)
  module R = Reader.Reading input A B e k using (after; face)
  module Base = Reader.Reading.R input A B e k using (target; target-fixed)
  module M = Reader.Reading.M input A B e k using (f)
  module F = Reader.Reading.F input A B e k using (raw; ImageData; module ImageData)
  module Q = Reader.Reading.Q input A B e k using (Calibration)
  module D = Diagram.Reading input A B e k using (circle-raw; carrier-raw; first-reading)
  module C = Caps.Common input A B e using (reads)

  before : T.map (M.f ∘ Source.core) (I.source i0) ≡ T.map M.f (I.target i0)
  before = T.chain Source.core M.f I.before refl
  after : T.map (M.f ∘ Source.core) (I.source i1) ≡ Base.target-fixed
  after = T.chain Source.core M.f I.after R.after
  common : T.map (M.f ∘ Source.core) (I.source i1) ≡ Base.target-fixed
  common = edge-path (C.reads true) (C.reads false) (C.reads true) (C.reads false)
  gauge : after ≡ common
  gauge t j T.top = Steps.Reading.core-gauge input A B e k true t j
  gauge t j T.bottom = Steps.Reading.core-gauge input A B e k false t j
  gauge t j T.outgoing = Steps.Reading.core-gauge input A B e k true t j
  gauge t j T.incoming = Steps.Reading.core-gauge input A B e k false t j
  reading : T.read (M.f ∘ Source.core) before D.circle-raw ≡ F.raw
  reading = sym (T.sequential Source.core M.f
      {x = I.source i0} {y = I.target i0} {w = T.map M.f (I.target i0)}
      I.before refl D.circle-raw)
    ∙ cong (T.read M.f {u = I.target i0} {v = T.map M.f (I.target i0)} refl)
        D.first-reading ∙ transportRefl F.raw

  module At (d : F.ImageData) (c : Q.Calibration d) where
    module Frames = T.TwoMaps Source.core M.f
      {x = I.source i0} {x′ = I.source i1}
      {y = I.target i0} {y′ = I.target i1}
      {z = Base.target d i0} {z′ = Base.target d i1}
      I.source I.target (Base.target d)
      I.before I.after refl R.after I.face (R.face d c) using (pasted)
    module Image = Compose.Diagram.Common Source.core M.f
      {x = I.source i0} {x′ = I.source i1}
      {y = I.target i0} {y′ = I.target i1}
      {z = Base.target d i0} {z′ = Base.target d i1}
      I.source I.target (Base.target d) I.before I.after refl R.after
      I.face (R.face d c) D.circle-raw D.carrier-raw F.raw
      D.first-reading (transportRefl F.raw) common gauge (F.ImageData.cell d)
      using (face; adjustment; original; image; comparison)
