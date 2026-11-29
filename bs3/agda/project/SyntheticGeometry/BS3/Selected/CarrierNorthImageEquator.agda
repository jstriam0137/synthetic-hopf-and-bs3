{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthImageEquator where

-- Move the entire actual north hemisphere image along the complete
-- equator-frame equality, including its two higher gauge calibrations.
-- The source and target squares of the comparison remain fixed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.CarrierEndpointBindings as Endpoints
import SyntheticGeometry.BS3.Selected.CarrierReflectedBinding as Reflection
import SyntheticGeometry.BS3.Selected.CarrierHemisphereImage as Hemisphere
import SyntheticGeometry.BS3.Selected.SquareEdges as E

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module F = Frame.Reading input A B e k
  module M = Image.Reading input A B e k
  module I = Induced.Reading input A B e k
  module Ends = Endpoints.Reading input A B e k
  module Reflect = Reflection.Reading input A B e k
  module H = Hemisphere.Reading input A B e k

  Calibration : F.ImageData → Type₀
  Calibration d = (refl ∙ I.reads S.north ≡ F.ImageData.outgoing d)
    × (cong (cong M.f) (M.Source.reflected-mark S.north) ∙ M.final-read S.north
      ≡ F.ImageData.incoming d)
  actual-calibration : Calibration F.actual
  actual-calibration = sym (lUnit (I.reads S.north)) , Reflect.reflected S.north

  normalize : (d : F.ImageData) → Calibration d
    → H.source .fst S.north ≡ M.At.native S.north
  normalize d c = M.normalized-cell S.north
    ∙ cong (E.change (I.reads S.north) (I.reads S.south)
        (I.reads S.north) (M.final-read S.north))
      (E.map-change M.f M.Source.north-mark M.Source.south-mark refl
        (M.Source.reflected-mark S.north) (M.Source.raw S.north))
    ∙ E.compose-change (cong (cong M.f) M.Source.north-mark)
      (cong (cong M.f) M.Source.south-mark) refl
      (cong (cong M.f) (M.Source.reflected-mark S.north))
      (I.reads S.north) (I.reads S.south) (I.reads S.north) (M.final-read S.north) F.raw
    ∙ (λ t → E.change (Ends.north t) (Ends.south t) (c .fst t) (c .snd t) F.raw)
    ∙ F.ImageData.cell d

  actual-image : normalize F.actual actual-calibration ≡ H.image S.north
  actual-image = refl
  equatorial-calibration : Calibration F.equatorial
  equatorial-calibration = subst Calibration F.complete actual-calibration
  equatorial-image : H.source .fst S.north ≡ M.At.native S.north
  equatorial-image = normalize F.equatorial equatorial-calibration
  complete-image : H.image S.north ≡ equatorial-image
  complete-image = sym actual-image
    ∙ cong (λ d → normalize (d .fst) (d .snd))
      (λ t → F.complete t , subst-filler Calibration F.complete actual-calibration t)
