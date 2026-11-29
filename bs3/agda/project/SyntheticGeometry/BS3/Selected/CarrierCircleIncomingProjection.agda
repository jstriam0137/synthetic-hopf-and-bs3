{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierCircleIncomingProjection where

-- The exact incoming component of the full raw circle/core/chart
-- comparison. Its frame-evaluation correction remains explicit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCircleRawComposition as Raw
import SyntheticGeometry.BS3.Selected.CarrierReadComposition as Frame
import SyntheticGeometry.BS3.Selected.CarrierReadTotalProjection as Projection
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.PairReflectionPasting as Pair
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as Functor
import SyntheticGeometry.BS3.Selected.WhiskeredCompositionProjection as Cancel

module Motion (input : Signed.Info not) (B : Type₀) (k : B) (b : Bool) where
  module R = Raw.Motion input B k b
    using (source-frame; core-frame; plane-frame; first; second; direct; complete)
  module D = Raw.Motion.D input B k b using (core; circle-column)
  module E = Raw.Motion.E input B k b using (chart)
  module P = Raw.Motion.P input B k b using (plane)
  module Read = Raw.Motion.Read input B k b using (i; j)
  module Given = Raw.Motion.Raw input B k b using (actual-projection)
  module F = Frame.Composition D.core E.chart (D.circle-column b) true false using (incoming)
  module Full = Projection.Composition D.core E.chart R.source-frame R.core-frame R.plane-frame
    R.first R.second R.direct R.complete using (incoming)
  module Q = Pair.Diagram D.core E.chart (J.push true (not b)) (J.push false (not b))
    using (incoming)

  FrameType = Frame.Frame (cong P.plane (sym (input .fst (J.inl true))))
    (cong P.plane (input .fst (J.inl false)))
  backward : FrameType → P.plane (J.inl false) ≡ P.plane (J.inl true)
  backward d = d .snd .fst
  first = cong (Frame.post E.chart) R.first
  second = R.second
  row = Functor.composition D.core E.chart (J.push false (not b)) (sym (J.push true (not b)))
  correction = sym (congFunct (λ frame → frame T.incoming)
    (cong (T.map E.chart) Read.i) Read.j)

  inner : cong (cong (sym ∘ backward)) R.complete
      ∙ congFunct (sym ∘ backward) first second ≡ Q.incoming
  inner = cong (λ h → cong (cong sym) h ∙ congFunct (sym ∘ backward) first second) F.incoming
    ∙ Cancel.factor backward sym first second row

  incoming : cong (cong (λ frame → frame T.incoming)) Given.actual-projection
    ≡ Q.incoming ∙ correction
  incoming = Full.incoming ∙ cong (_∙ correction) inner
