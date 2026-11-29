{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierCircleRawComposition where

-- The exact complete raw circle/core/chart diagram at either pole.
-- Its readback uses the original fromPathP readers and preserves the
-- full four-edge projection correction before any read2 map is applied.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierColumns as Columns
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.CarrierReadComposition as Frame
import SyntheticGeometry.BS3.Selected.CarrierReadTotal as Total
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude

module Motion (input : Signed.Info not) (B : Type₀) (k : B) (b : Bool) where
  module D = Columns.Draw Bool not (input .fst)
    using (core; circle-column; drawing)
  module F = Fixed.Motion input B k using (module E; module P)
  module E = F.E using (chart)
  module P = F.P using (plane; shared)

  source-frame : Frame.Frame (sym (input .fst (J.inl true))) (input .fst (J.inl false))
  source-frame = Frame.read (D.circle-column b) true false
  core-frame : Frame.Frame (cong D.core (sym (input .fst (J.inl true))))
    (cong D.core (input .fst (J.inl false)))
  core-frame = Frame.read (D.drawing (J.inl b)) true false
  plane-frame : Frame.Frame (cong P.plane (sym (input .fst (J.inl true))))
    (cong P.plane (input .fst (J.inl false)))
  plane-frame = Frame.read (P.shared b) true false

  first : Frame.post D.core source-frame ≡ core-frame
  first = Frame.natural D.core (D.circle-column b) true false
  second : Frame.post E.chart core-frame ≡ plane-frame
  second = Frame.natural E.chart (D.drawing (J.inl b)) true false
  direct : Frame.post P.plane source-frame ≡ plane-frame
  direct = Frame.natural P.plane (D.circle-column b) true false
  complete : direct ≡ cong (Frame.post E.chart) first ∙ second
  complete = Frame.composition D.core E.chart (D.circle-column b) true false

  module Raw = Total.Composition D.core E.chart source-frame core-frame plane-frame
    first second direct complete
    using (adjust; actual-complete; actual-projection; actual-readback; module ActualReader)
  module Read = Raw.ActualReader using (i; j; α; β; γ)

  first-reader : Read.α
    ≡ fromPathP (Longitude.read-map D.core (D.circle-column b) true false)
  first-reader = Total.actual-reader D.core first
  second-reader : Read.β
    ≡ fromPathP (Longitude.read-map E.chart (D.drawing (J.inl b)) true false)
  second-reader = Total.actual-reader E.chart second
  readback : fromPathP (Longitude.read-map P.plane (D.circle-column b) true false)
    ≡ cong Raw.adjust Raw.actual-projection ∙ Read.γ
  readback = sym (Total.actual-reader P.plane direct) ∙ Raw.actual-readback
