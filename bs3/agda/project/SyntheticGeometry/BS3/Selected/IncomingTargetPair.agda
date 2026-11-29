{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.IncomingTargetPair where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.IncomingCompatibilityRaw as Raw
import SyntheticGeometry.BS3.Selected.CarrierCircleRawComposition as Frame
import SyntheticGeometry.BS3.Selected.CarrierCirclePairComposition as Compose
import SyntheticGeometry.BS3.Selected.CarrierPlaneIncomingBridge as Plane
import SyntheticGeometry.BS3.Selected.CarrierSourceReflectionFaces as Faces
import SyntheticGeometry.BS3.Selected.FunctionEvaluationComposition as Eval
import SyntheticGeometry.BS3.Selected.PairReflectionPasting as Pair
import SyntheticGeometry.BS3.Selected.ScalarPastingGaugeTail as Tail

module Reading (input : Signed.Info not) (B : Type₀) (k : B) where
  module At (b : Bool) where
    module R = Frame.Motion input B k b
    module H = Raw.Reading.At input B k b
    module Q = Pair.Diagram R.D.core R.E.chart (J.push true b) (J.push false b)
    module P = Pair.Diagram R.D.core R.E.chart (J.push true (not b)) (J.push false (not b))

    outgoing : H.raw-out ≡ Q.outgoing
    outgoing = rUnit H.raw-out
      ∙ cong (H.raw-out ∙_) (sym (Eval.component (cong (T.map R.E.chart) R.Read.i) R.Read.j T.outgoing))
      ∙ H.out
    incoming : H.raw-in ≡ P.incoming
    incoming = rUnit H.raw-in
      ∙ cong (H.raw-in ∙_) (sym (Eval.component (cong (T.map R.E.chart) R.Read.i) R.Read.j T.incoming))
      ∙ H.inc

  module Native (A : Type₀) (e : A ≃ B) (b : Bool) where
    module P = Plane.Reading input A B e k b
    module Q = At.P b
    module E = Faces.Reading input B k
    g : P.Plane.plane (J.inl true) ≡ P.Plane.plane (J.inl false)
      → P.L.read2 (P.Plane.plane (J.inl true)) ≡ P.L.read2 (P.Plane.plane (J.inl false))
    g = cong P.L.read2
    target = P.I.target
    mark = cong (cong P.Plane.plane) (P.C.reflected-mark b)
    turn = P.N.reflected (J.inl b)
    first = P.P.leg-mark (not b)
    before = P.P.incoming-mark b
    Source = mark ∙ first ≡ before ∙ turn
    form : Source → P.Bridge.whisker (P.Out.tail i1) ≡ P.In.tail i1
    form source = sym (cong P.Bridge.whisker P.Out.tail) ∙ P.Bridge.phi P.raw
      ∙ Tail.Diagram.tail g mark turn before first (P.R.edge (not b)) target source P.I.reader

    head = cong (λ h → cong (cong P.Plane.plane) h ∙ first) (E.circle b)
    native = form (head ∙ Q.pasted)
    compare : P.bridge ≡ native
    compare = cong form (E.native b ∙ cong (head ∙_) (Compose.Motion.composition input B k b))
