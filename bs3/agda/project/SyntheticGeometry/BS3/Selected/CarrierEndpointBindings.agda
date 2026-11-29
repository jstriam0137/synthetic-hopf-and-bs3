{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierEndpointBindings where

-- Use both corrected calibration proofs from the endpoint solver. Its two
-- global paths retain the fixed marks and both complete target caps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.PoleCompatibilityCalibration as Solutions

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  private
    module Source = Panel.Motion input using (north-mark; south-mark)
    module I = Induced.Reading input A B e k using (reads)
    module M where
      module At = Image.Reading.At input A B e k using (north; south)
    f = Image.Reading.f input A B e k

  south : cong (cong f) Source.south-mark ∙ I.reads S.south
    ≡ M.At.south S.south
  south = Solutions.Reading.south input A B e k

  north : cong (cong f) Source.north-mark ∙ I.reads S.north
    ≡ M.At.north S.north
  north = Solutions.Reading.north input A B e k
