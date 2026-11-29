{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=32 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthScalarTargetWord where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (false; not)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.CarrierCircleRawComposition as Circle
import SyntheticGeometry.BS3.Selected.CarrierEquatorReadingData as Equator
import SyntheticGeometry.BS3.Selected.CarrierSouthFrameReadingData as Frame
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneDiagram as Plane
import SyntheticGeometry.BS3.Selected.CarrierSouthNativeReadingBinding as Native
import SyntheticGeometry.BS3.Selected.ScalarTargetReaderWord as Word

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module R = Circle.Motion input B k false using (module E; module Read; module Raw)
  module Q = Equator.Motion input B k false using (target; frame; normalizer)
  module L = U.Longitude A B e using (read2)
  module F = Frame.Reading input A B e k using (edges)
  module P = Plane.Reading input A B e using (after)
  module N = Native.Reading input A B e k using (edge-change)

  module At (edge : T.Edge) where
    a = cong (λ f → f edge) (cong (T.map R.E.chart) R.Read.i)
    b = cong (λ f → f edge) R.Read.j
    n = cong (λ f → f edge) Q.normalizer
    u = cong (λ f → f edge) Q.target
    norm = cong (cong (λ f → f edge)) Q.frame
    v = cong (λ f → f edge) P.after
    w = cong (λ f → f edge) F.edges
    change = cong (cong (λ f → f edge)) N.edge-change
    d = cong (λ f → f edge) (R.Raw.actual-projection i0)
    δ = cong (cong (λ f → f edge)) R.Raw.actual-projection
    module W = Word.Construction (cong L.read2) a b n u norm v w change d
    word = W.word δ
