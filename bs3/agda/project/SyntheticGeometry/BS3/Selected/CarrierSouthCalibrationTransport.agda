{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthCalibrationTransport where

-- The two projections of the existing transported south calibration.
-- The whole frame path, including its raw cell, remains F.complete.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthImageEquator as Image
import SyntheticGeometry.BS3.Selected.PairedPathTransport as Pair

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Q = Image.Reading input A B e k
    using (module F; module M; module I; actual-calibration; equatorial-calibration)
  module F = Q.F using (ImageData; module ImageData; actual; equatorial; complete)
  module M = Q.M using (f; module Source; final-read)
  module I = Q.I using (reads)

  Outgoing : Type₀
  Outgoing = cong M.f (M.Source.leg S.south) ≡ S.merid S.south
  Incoming : Type₀
  Incoming = cong M.f (sym (M.Source.incoming S.south)) ≡ S.merid S.north

  module T = Pair.Construction {D = F.ImageData} {A = Outgoing} {B = Incoming}
    F.ImageData.outgoing F.ImageData.incoming
    (refl ∙ I.reads S.south)
    (cong (cong M.f) (M.Source.reflected-mark S.south) ∙ M.final-read S.south)
    using (first; second; paired)

  outgoing : Q.equatorial-calibration .fst
    ≡ Q.actual-calibration .fst ∙ cong F.ImageData.outgoing F.complete
  outgoing = T.first {d = F.actual} {e = F.equatorial} F.complete Q.actual-calibration

  incoming : Q.equatorial-calibration .snd
    ≡ Q.actual-calibration .snd ∙ cong F.ImageData.incoming F.complete
  incoming = T.second {d = F.actual} {e = F.equatorial} F.complete Q.actual-calibration

  paired : Q.equatorial-calibration ≡
    (Q.actual-calibration .fst ∙ cong F.ImageData.outgoing F.complete ,
     Q.actual-calibration .snd ∙ cong F.ImageData.incoming F.complete)
  paired = T.paired {d = F.actual} {e = F.equatorial} F.complete Q.actual-calibration
