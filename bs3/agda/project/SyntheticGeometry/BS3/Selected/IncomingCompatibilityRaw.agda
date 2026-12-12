{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.IncomingCompatibilityRaw where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.CarrierCircleIncomingProjection as Incoming
import SyntheticGeometry.BS3.Selected.CarrierCircleRawComposition as Raw
import SyntheticGeometry.BS3.Selected.CarrierCirclePairComposition as Composition
import SyntheticGeometry.BS3.Selected.CarrierReadComposition as Frame
import SyntheticGeometry.BS3.Selected.CarrierReadTotalProjection as Projection
import SyntheticGeometry.BS3.Selected.PairReflectionPasting as Pasting
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T

private
  cancel-frame : ∀ {ℓ} {A : Type ℓ} {x y z w : A}
    (raw : x ≡ y) (frame : y ≡ z) (p : x ≡ w) (q : w ≡ z) (row : x ≡ z)
    → raw ≡ (p ∙ q) ∙ sym frame → p ≡ row ∙ sym q
    → raw ∙ frame ≡ row
  cancel-frame raw frame p q row outer inner =
    cong (_∙ frame) (outer
      ∙ cong (_∙ sym frame) (cong (_∙ q) inner ∙ compPathr-cancel q row))
    ∙ compPathr-cancel frame row

module Reading (input : Signed.Info not) (B : Type₀) (k : B) where
  module At (b : Bool) where
    private
      module R = Raw.Motion input B k b
      module V = Projection.Composition R.D.core R.E.chart
        R.source-frame R.core-frame R.plane-frame R.first R.second R.direct R.complete
      module F = Frame.Composition R.D.core R.E.chart (R.D.circle-column b) true false
      module Q = Pasting.Diagram R.D.core R.E.chart (J.push true b) (J.push false b)

    raw-out = cong (cong (λ frame → frame T.outgoing)) R.Raw.actual-projection
    frame-out = congFunct (λ frame → frame T.outgoing) (cong (T.map R.E.chart) R.Read.i) R.Read.j
    out : raw-out ∙ frame-out ≡ Q.outgoing
    out = cancel-frame raw-out frame-out (cong (cong fst) F.complete)
      (congFunct fst F.first F.second) Q.outgoing V.outgoing F.outgoing

    module P = Pasting.Diagram R.D.core R.E.chart (J.push true (not b)) (J.push false (not b))
    raw-in = cong (cong (λ frame → frame T.incoming)) R.Raw.actual-projection
    frame-in = congFunct (λ frame → frame T.incoming) (cong (T.map R.E.chart) R.Read.i) R.Read.j
    inc : raw-in ∙ frame-in ≡ P.incoming
    inc = cong (_∙ frame-in) (Incoming.Motion.incoming input B k b)
      ∙ compPathr-cancel frame-in _
