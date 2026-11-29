{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthTargetReadingData where

-- Extend the exact whole raw circle/core/chart comparison through read2
-- and the prescribed native south normalizer. The complete resulting
-- frame-and-cell reading moves as one datum.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (false; not)
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCircleReadingData as Raw
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneDiagram as Plane
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneLaw as Law
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module R = Raw.Motion input B k false
    using (Fill; source; target; direct; composed; comparison; module D)
  module L = U.Longitude A B e using (read2)
  module N = Native.Reading input A B e using (native-south)
  module P = Plane.Reading.Reader input A B e using (target)

  Frame : Type₀
  Frame = T.Frame {X = S.Susp (S.Susp A)} S.north S.south
  Fill : Frame → Type₀
  Fill = T.Fill
  module D = Data.Family Fill
  module M = Data.Mapping R.Fill Fill (T.map L.read2) (λ _ → Square.map-square L.read2)

  source : D.Total
  source = M.total R.source
  finish : D.Total
  finish = P.target i1 , N.native-south
  native : D.Data (M.total R.target) finish
  native .fst = P.target
  native .snd = Law.cell input A B e

  direct : D.Data source finish
  direct = D.compose (M.map R.direct) native
  composed : D.Data source finish
  composed = D.compose (M.map R.composed) native
  comparison : direct ≡ composed
  comparison = cong (λ r → D.compose (M.map r) native) R.comparison
  projection : fst direct ≡ fst composed
  projection = cong fst comparison
