{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierCircleFixedSteps where

-- The two actual common-circle routes have fixed-vertex square-action
-- normal forms.  Their exact axis/reader gauge comparisons are kept;
-- the Sigma-boundary reindexing correction is explicitly discharged.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCommonCaps as Common
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.CarrierAxisReading as Axis
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.TwoPoleFixedActionSquare as Fixed
import SyntheticGeometry.BS3.Selected.TwoPoleMarkedActionProjection as Marked
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as Functor
import SyntheticGeometry.BS3.Selected.SquareEdges as E

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module C = Common.Reading input A B e k
  module Src = C.Source
  module I = Induced.Reading input A B e k
  module Ax = Axis.Reading input A B e k
  module N = Native.Reading input A B e

  core-leg : Bool → Src.P.n ≡ Src.P.s
  core-leg = C.core-leg
  core-read : (b : Bool) → cong C.f (core-leg b) ≡ C.Target.leg b
  core-read = C.core-read
  core-mapped : (b : Bool) → cong C.Target.map (Src.C.leg b) ≡ cong C.f (core-leg b)
  core-mapped = C.core-mapped
  core-gauge : (b : Bool) → core-mapped b ∙ core-read b ≡ C.Target.reads b
  core-gauge = C.core-gauge

  core-marking : C.marking-comparison
    ≡ T.fixed-compose core-mapped core-read ∙ cong T.fixed-path (funExt core-gauge)
  core-marking = refl

  plane-gauge : (b : Bool)
    → cong (cong N.L.read2) (N.P.leg-mark b) ∙ N.edge b ≡ C.Target.reads b
  plane-gauge b = sym (Functor.with-tail N.P.P.plane N.L.read2
    (J.push true b) (sym (J.push false b)) (sym (rUnit (C.Target.leg b))))
  plane-marking : N.reader-composition
    ≡ T.fixed-compose (λ b → cong (cong N.L.read2) (N.P.leg-mark b)) N.edge
      ∙ cong T.fixed-path (funExt plane-gauge)
  plane-marking = refl

  module NorthCore = Fixed.North Src.P.Draw.core C.f Src.C.leg core-leg C.Target.leg
    Src.Existing.leg-mark core-read Src.circle-caps
  module SouthCore = Fixed.South Src.P.Draw.core C.f Src.C.leg core-leg C.Target.leg
    Src.Existing.leg-mark core-read Src.circle-caps
  module NorthPlane = Fixed.North N.P.P.plane N.L.read2 Src.C.leg
    (λ b → U.arc (J.inl b)) C.Target.leg N.P.leg-mark N.edge Src.circle-caps
  module SouthPlane = Fixed.South N.P.P.plane N.L.read2 Src.C.leg
    (λ b → U.arc (J.inl b)) C.Target.leg N.P.leg-mark N.edge Src.circle-caps

  module NC = Marked.North.Composition Src.P.Draw.core C.f Src.core-mark C.marking
    Src.circle-caps C.marking-comparison
  module SC = Marked.South.Composition Src.P.Draw.core C.f Src.core-mark C.marking
    Src.circle-caps C.marking-comparison
  module NP = Marked.North.Composition N.P.P.plane N.L.read2 N.plane-mark N.reader-mark
    Src.circle-caps N.reader-composition
  module SP = Marked.South.Composition N.P.P.plane N.L.read2 N.plane-mark N.reader-mark
    Src.circle-caps N.reader-composition

  north-core : NC.Step.square ∙ NC.marking-square
    ≡ NorthCore.sequential
      ∙ (λ i → E.change (core-gauge true i) (core-gauge false i)
        (core-gauge true i) (core-gauge false i) NorthCore.raw)
  north-core = cong (λ h → NC.Step.square ∙ cong NorthCore.adjust h) core-marking
    ∙ NorthCore.corrected C.Target.reads core-gauge
  south-core : SC.Step.square ∙ SC.marking-square
    ≡ SouthCore.sequential
      ∙ (λ i → E.change (core-gauge true i) (core-gauge false i)
        (core-gauge false i) (core-gauge true i) SouthCore.raw)
  south-core = cong (λ h → SC.Step.square ∙ cong SouthCore.adjust h) core-marking
    ∙ SouthCore.corrected C.Target.reads core-gauge
  north-plane : NP.Step.square ∙ NP.marking-square
    ≡ NorthPlane.sequential
      ∙ (λ i → E.change (plane-gauge true i) (plane-gauge false i)
        (plane-gauge true i) (plane-gauge false i) NorthPlane.raw)
  north-plane = cong (λ h → NP.Step.square ∙ cong NorthPlane.adjust h) plane-marking
    ∙ NorthPlane.corrected C.Target.reads plane-gauge
  south-plane : SP.Step.square ∙ SP.marking-square
    ≡ SouthPlane.sequential
      ∙ (λ i → E.change (plane-gauge true i) (plane-gauge false i)
        (plane-gauge false i) (plane-gauge true i) SouthPlane.raw)
  south-plane = cong (λ h → SP.Step.square ∙ cong SouthPlane.adjust h) plane-marking
    ∙ SouthPlane.corrected C.Target.reads plane-gauge
