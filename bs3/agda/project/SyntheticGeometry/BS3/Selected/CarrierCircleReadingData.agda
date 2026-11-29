{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierCircleReadingData where

-- The full raw circle/core/chart comparison as one dependent datum.
-- Its frame path and reader move together, including all eta and
-- composition corrections from the actual full-frame naturality proof.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCircleRawComposition as Raw
import SyntheticGeometry.BS3.Selected.CarrierReadTotal as Total
import SyntheticGeometry.BS3.Selected.TotalSquareReadComposition as Square
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data

module Motion (input : Signed.Info not) (B : Type₀) (k : B) (b : Bool) where
  module R = Raw.Motion input B k b
    using (source-frame; plane-frame; direct; module P; module Raw; module Read)
  module P = R.P using (plane)
  module W = R.Raw using (actual-projection; actual-readback)
  module Q = R.Read using (i; j; γ)
  Y = J.join Bool (J.join Bool B)
  Frame : Type₀
  Frame = T.Frame {X = Y} (J.inl true) (J.inl false)
  Fill : Frame → Type₀
  Fill = T.Fill
  module D = Data.Family Fill

  source : D.Total
  source = Square.post P.plane (Total.embed R.source-frame)
  target : D.Total
  target = Total.embed R.plane-frame
  direct : D.Data source target
  direct = D.from-path (Total.actual P.plane R.direct)
  composed : D.Data source target
  composed = W.actual-projection i1 , Q.γ
  comparison : direct ≡ composed
  comparison = D.assemble {s = source} {t = target} W.actual-projection W.actual-readback
