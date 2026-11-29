{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthIncomingEquatorBridge where

-- The gauge-free bridge keeps the exact chosen reflected proof.
-- Its actual-to-equator motion cancels against the opposite outgoing
-- calibration as one complete scalar comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (true; false; not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthIncomingBridge as Original
import SyntheticGeometry.BS3.Selected.CarrierReflectedSouthCanonical as Canonical
import SyntheticGeometry.BS3.Selected.ScalarReaderBridge as Scalar
import SyntheticGeometry.BS3.Selected.ScalarMovingIncomingBridge as Moving
open import SyntheticGeometry.BS3.Selected.Circle using (Real)

module Reading (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) where
  module Old = Original.Reading input B e k
    using (bridge; out-source; out-calibration; source; calibration)
  module Source = Original.Reading.Source input B e k using (core; incoming; leg-mark)
  module C = Original.Reading.C input B e k using (reflected-mark)
  module P = Original.Reading.P input B e k using (reflected-mark)
  module M = Original.Reading.M input B e k using (f)
  module I = Original.Reading.I input B e k using (reads)
  module F = Original.Reading.F input B e k using (equatorial; module ImageData)
  module O = Original.Reading.O input B e k using (equatorial; complete; module ImageData)
  module R = Canonical.Reading input B e k using (normalized; reading)

  last₀ = I.reads S.north
  last₁ = O.ImageData.outgoing O.equatorial
  target = F.ImageData.incoming F.equatorial
  input-path = cong (cong M.f) (P.reflected-mark S.south)
  motion : last₀ ≡ last₁
  motion = cong O.ImageData.outgoing O.complete

  outgoing : Canonical.Reading.E.outgoing input B e k
    ≡ cong (λ q → input-path ∙ (q ∙ refl)) motion
  outgoing = refl
  incoming : Old.calibration
    ≡ cong (λ q → input-path ∙ (q ∙ refl)) motion ∙ R.normalized
  incoming = R.reading ∙ cong (_∙ R.normalized) outgoing

  module Calc = Scalar.Reading (cong M.f)
    (cong (cong Source.core) (C.reflected-mark false)) (P.reflected-mark S.south)
    Source.incoming (Source.leg-mark true) last₀ last₁ target
    Old.out-source Old.source using (bridge)
  module Move = Moving.Reading (cong M.f)
    (cong (cong Source.core) (C.reflected-mark false)) (P.reflected-mark S.south)
    Source.incoming (Source.leg-mark true) last₀ last₁ target
    Old.out-source Old.source motion R.normalized using (comparison; module B₀; module B₁)

  original : Old.bridge ≡ Calc.bridge Old.out-calibration Old.calibration
  original = refl
  normalized = Move.B₁.bridge
  comparison : Old.bridge ≡ normalized
  comparison = original ∙ cong₂ Calc.bridge refl incoming ∙ Move.comparison

