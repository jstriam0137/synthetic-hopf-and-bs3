{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SyntheticGeometry.BS3.Selected.CarrierReflectedSouthEquator where

-- Transport the chosen reflected proof along the full original frame,
-- retaining the source comparison, complete Pair face and canonical
-- circle-label comparison. The resulting normal form is explicit data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (false; not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierReflectedPoleBindingData as Data
import SyntheticGeometry.BS3.Selected.CarrierSouthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierReflectedLabels as Labels
import SyntheticGeometry.BS3.Selected.CarrierReflectedBinding as Binding
import SyntheticGeometry.BS3.Selected.CarrierReflectedGeometry as Geometry
import SyntheticGeometry.BS3.Selected.CarrierReflectedPoleGeometry as Pole
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
open import SyntheticGeometry.BS3.Selected.Circle using (Real)

module Reading (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) where
  module G = Data.Reading.At.G input B e k false using (actual; equatorial; complete)
  module C = Data.Reading.At.C input B e k false
    using (Labels; canonical; input; output; image; reading)
  module F = Frame.Reading input Real B e k
    using (ImageData; module ImageData; complete)
  module R = Binding.Reading input Real B e k using (reflected; module At)
  module Q = Geometry.Motion.At input B k S.south using (source; image)
  module P = Panel.Motion input using (reflected-mark)

  module Calc = Data.Reading.At.C.At input B e k false
    (P.reflected-mark S.south) Q.source G.actual C.canonical
    using (mapped; outgoing; ending; move; image-with; image-exact)

  binding-beta : (geometry : Calc.mapped ∙ Calc.outgoing ≡ Calc.ending ∙ Calc.move)
    → Calc.image-with geometry
      ≡ R.At.image-with S.south geometry (Labels.Reading.canonical input B e k false)
  binding-beta geometry = refl

  actual-image : C.image (P.reflected-mark S.south) Q.source G.actual C.canonical
    ≡ R.At.image-with S.south Q.image (Labels.Reading.canonical input B e k false)
  actual-image = sym Calc.image-exact
    ∙ binding-beta (Pole.Motion.South.actual-image input B k i0)
    ∙ cong (λ geometry → R.At.image-with S.south geometry
        (Labels.Reading.canonical input B e k false))
      (Pole.Motion.South.actual-image input B k)

  actual : R.reflected S.south
    ≡ C.image (P.reflected-mark S.south) Q.source G.actual C.canonical
  actual = Labels.Reading.image-beta input B e k false ∙ sym actual-image

  incoming-frame : cong F.ImageData.incoming F.complete ≡ cong C.output G.complete
  incoming-frame = refl

  normalized = C.image (P.reflected-mark S.south) Q.source G.equatorial C.canonical
  outgoing = cong (C.input (P.reflected-mark S.south)) G.complete

  reading : R.reflected S.south ∙ cong F.ImageData.incoming F.complete
    ≡ outgoing ∙ normalized
  reading = cong₂ _∙_ actual incoming-frame
    ∙ C.reading (P.reflected-mark S.south) Q.source G.complete C.canonical
