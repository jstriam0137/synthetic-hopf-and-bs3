{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthCircleComparison where

-- Cancel the intermediate complete-cap projections in the actual north
-- comparison.  The remaining route consists solely of the prescribed
-- source circle image, both marked square-action compositions, the native
-- plane image, and its explicit final unit adjustment.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthCalibration as Calibration
import SyntheticGeometry.BS3.Selected.CarrierCommonCaps as Common
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.CarrierNativeCapProjection as NativeProjection
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.TwoPoleCapSquares as Squares
import SyntheticGeometry.BS3.Selected.TwoPoleMarkedActionProjection as Marked
import SyntheticGeometry.BS3.Selected.CapRouteCancellation as Cancel
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.OuterColumns as O

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Src = Calibration.Source input
  module C = Common.Reading input A B e k
  module M = Calibration.Reading input A B e k
  module N = Native.Reading input A B e
  module NP = NativeProjection.Reading input A B e
  module Core = Marked.North.Composition Src.core M.M.f
    Src.CommonSource.core-mark C.marking Src.CommonSource.circle-caps C.marking-comparison
  module Plane = Marked.North.Composition N.P.P.plane N.L.read2
    N.plane-mark N.reader-mark Src.CommonSource.circle-caps N.reader-composition

  Cell : Type₀
  Cell = Squares.North C.Target.boundary
  direct : Cell
  direct = E.mapped C.Target.map (C.Target.reads true) (C.Target.reads false)
    (C.Target.reads true) (C.Target.reads false) (Src.C.circle-native true)

  common-alpha : C.Target.caps .fst .fst ≡ direct
  common-alpha = Squares.north-action C.Target.map
    {r = Src.C.leg} {t = C.Target.leg} C.Target.reads Src.CommonSource.circle-caps
  source-leg : Bool → Src.P.n ≡ Src.P.s
  source-leg b = O.pair (Src.P.Draw.local-edge true (J.inl b))
    (Src.P.Draw.local-edge false (J.inl b))
  source-alpha : Src.CommonSource.caps .fst .fst
    ≡ E.mapped Src.core (Src.leg-mark true) (Src.leg-mark false)
      (Src.leg-mark true) (Src.leg-mark false) (Src.C.circle-native true)
  source-alpha = Squares.north-action Src.core
    {r = Src.C.leg} {t = source-leg}
    Src.leg-mark Src.CommonSource.circle-caps

  core-step : M.send (E.mapped Src.core (Src.leg-mark true) (Src.leg-mark false)
      (Src.leg-mark true) (Src.leg-mark false) (Src.C.circle-native true)) ≡ direct
  core-step = Core.Step.square ∙ Core.marking-square
  plane-step : NP.read-north (E.mapped N.P.P.plane
      (N.P.leg-mark true) (N.P.leg-mark false) (N.P.leg-mark true) (N.P.leg-mark false)
      (Src.C.circle-native true)) ≡ direct
  plane-step = Plane.Step.square ∙ Plane.marking-square

  core-equation : cong M.cap-cell C.circle-composition ∙ common-alpha
    ≡ M.new-read ∙ cong M.send source-alpha ∙ core-step
  core-equation = Core.original
  plane-equation : cong M.cap-cell NP.composed ∙ common-alpha
    ≡ Squares.north-action N.L.read2 N.edge N.plane-caps
      ∙ cong NP.read-north (Squares.north-action N.P.P.plane N.P.leg-mark Src.CommonSource.circle-caps)
      ∙ plane-step
  plane-equation = Plane.original

  source-projection : cong M.cap-cell C.complete-image ∙ common-alpha
    ≡ M.read-cell Src.P.panel ∙ sym (cong M.send Src.circle-image) ∙ core-step
  source-projection = cong (_∙ common-alpha) M.common-square-comparison
    ∙ cong (λ p → (M.read-cell Src.P.panel ∙ p ∙ sym M.new-read
        ∙ cong M.cap-cell C.circle-composition) ∙ common-alpha)
      (congFunct M.send (sym Src.circle-image) (sym source-alpha))
    ∙ Cancel.source (M.read-cell Src.P.panel) (cong M.send Src.circle-image)
      (cong M.send source-alpha) M.new-read (cong M.cap-cell C.circle-composition)
      common-alpha core-step core-equation

  target-projection : cong M.cap-cell N.from-common
    ≡ common-alpha ∙ sym plane-step ∙ cong NP.read-north (N.P.image true) ∙ N.north-adjust
  target-projection = NP.north
    ∙ cong (λ p → sym (cong M.cap-cell NP.composed)
        ∙ Squares.north-action N.L.read2 N.edge N.plane-caps ∙ p ∙ N.north-adjust)
      (congFunct NP.read-north
        (Squares.north-action N.P.P.plane N.P.leg-mark Src.CommonSource.circle-caps)
        (N.P.image true))
    ∙ Cancel.target (cong M.cap-cell NP.composed) common-alpha
      (Squares.north-action N.L.read2 N.edge N.plane-caps)
      (cong NP.read-north
        (Squares.north-action N.P.P.plane N.P.leg-mark Src.CommonSource.circle-caps))
      plane-step (cong NP.read-north (N.P.image true)) N.north-adjust plane-equation

  comparison : cong M.cap-cell C.complete-image ∙ cong M.cap-cell N.from-common
    ≡ M.read-cell Src.P.panel ∙ sym (cong M.send Src.circle-image) ∙ core-step
      ∙ sym plane-step ∙ cong NP.read-north (N.P.image true) ∙ N.north-adjust
  comparison = cong (cong M.cap-cell C.complete-image ∙_) target-projection
    ∙ assoc (cong M.cap-cell C.complete-image) common-alpha tail
    ∙ cong (_∙ tail) source-projection
    ∙ sym (assoc (M.read-cell Src.P.panel)
      (sym (cong M.send Src.circle-image) ∙ core-step) tail)
    ∙ cong (M.read-cell Src.P.panel ∙_)
      (sym (assoc (sym (cong M.send Src.circle-image)) core-step tail))
    where
    tail = sym plane-step ∙ cong NP.read-north (N.P.image true) ∙ N.north-adjust
