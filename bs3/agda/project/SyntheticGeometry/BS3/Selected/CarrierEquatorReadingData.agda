{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierEquatorReadingData where

-- Retain the whole equatorial raw reader and the native column
-- normalizer as one complete dependent datum. The explicit pole-unit
-- correction is preserved by the exact normalization comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCircleRawComposition as Raw
import SyntheticGeometry.BS3.Selected.CarrierEquatorNormalization as Equator
import SyntheticGeometry.BS3.Selected.CarrierReadTotal as Total
import SyntheticGeometry.BS3.Selected.TotalSquareReadComposition as Square
import SyntheticGeometry.BS3.Selected.ColumnNormalization as Normalization
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data
import SyntheticGeometry.BS3.Selected.DependentReadingNormalize as Normalize

module Motion (input : Signed.Info not) (B : Type₀) (k : B) (b : Bool) where
  module R = Raw.Motion input B k b using (core-frame; plane-frame; second; module E; module P)
  module E = R.E using (chart)
  module P = R.P using (shared)
  module Q = Equator.Motion.At input B k b
    using (equatorial; module Reading)
  module N = Normalization.Construction input B using (north; south; reflected; direct)

  Frame : Type₀
  Frame = T.Frame {X = J.join Bool (J.join Bool B)} (J.inl true) (J.inl false)
  Fill : Frame → Type₀
  Fill = T.Fill
  module D = Data.Family Fill

  source : D.Total
  source = Square.post E.chart (Total.embed R.core-frame)
  middle : D.Total
  middle = Total.embed R.plane-frame
  first : D.Data source middle
  first = D.from-path (Total.actual E.chart R.second)

  normalizer : fst middle ≡ T.quad (U.arc (J.inl true)) (U.arc (J.inl false))
      (U.arc (J.inl b)) (U.arc (J.inl (not b)))
  normalizer t = T.quad (N.north t) (N.south t)
    (U.arc (J.inl b)) (N.reflected (J.inl b) t)
  finish : D.Total
  finish = normalizer i1 , N.direct (J.inl b) (P.shared b)
  last : D.Data middle finish
  last = normalizer , refl

  target : fst source ≡ fst finish
  target t T.top = N.north t
  target t T.bottom = N.south t
  target t T.outgoing = Q.Reading.outgoing Q.equatorial t
  target t T.incoming = (Q.Reading.incoming Q.equatorial ∙ N.reflected (J.inl b)) t
  frame : fst first ∙ normalizer ≡ target
  frame t j T.top = lUnit N.north (~ t) j
  frame t j T.bottom = lUnit N.south (~ t) j
  frame t j T.outgoing = rUnit (Q.Reading.outgoing Q.equatorial) (~ t) j
  frame t j T.incoming = (Q.Reading.incoming Q.equatorial ∙ N.reflected (J.inl b)) j

  normalized : D.Data source finish
  normalized = target , Q.Reading.cell Q.equatorial
  composed : D.Data source finish
  composed = D.compose first last
  module Calculation = Normalize.Construction Fill (fst first) normalizer target
    (snd source) (snd middle) (snd first) frame using (comparison)
  comparison : normalized ≡ composed
  comparison = Calculation.comparison
