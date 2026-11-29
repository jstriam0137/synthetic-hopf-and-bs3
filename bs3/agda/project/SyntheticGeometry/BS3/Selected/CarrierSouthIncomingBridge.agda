{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthIncomingBridge where

-- The complete chosen incoming and opposite outgoing tails over one
-- arbitrary common gauge. The bridge itself does not depend on it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (true; false; not)
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthNormalizerData as Pole
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierRelativePanel as Circle
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.CarrierSouthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierReflectedBinding as Reflection
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData as Opposite
import SyntheticGeometry.BS3.Selected.CarrierNorthFrameImage as OutFrame
import SyntheticGeometry.BS3.Selected.CarrierCommonCapData as Common
import SyntheticGeometry.BS3.Selected.ScalarOutgoingGaugeSolver as Outgoing
import SyntheticGeometry.BS3.Selected.ScalarPastingGaugeTail as Tail
import SyntheticGeometry.BS3.Selected.SharedIncomingGaugeBridge as Shared
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange
open import SyntheticGeometry.BS3.Selected.Circle using (Real)

module Reading (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) where
  module Source = Pole.Source input using (core; incoming; leg-mark)
  module SrcImage = Pole.Source.Image input using (face)
  module C = Circle.Source input using (reflected-mark)
  module P = Panel.Motion input using (reflected-mark)
  module M = Image.Reading input Real B e k using (f)
  module I = Induced.Reading input Real B e k using (reads)
  module F = Frame.Reading input Real B e k using (equatorial; complete; module ImageData)
  module R = Reflection.Reading input Real B e k using (reflected)
  module Target = Common.Common input Real B e using (map; reads)
  module OutImage = Opposite.SourceNorth.Image input using (face)
  module O = OutFrame.Reading input Real B e k
    using (equatorial; complete; module ImageData)

  marked = cong (cong Target.map) (C.reflected-mark false)
  common = Target.reads true
  raw = cong (cong M.f) (Source.leg-mark true) ∙ I.reads S.north
  out-source : refl ∙ Source.leg-mark true ≡ Source.leg-mark true ∙ refl
  out-source t j = OutImage.face t j SyntheticGeometry.BS3.Selected.SquareRebaseInterchange.outgoing
  out-calibration : refl ∙ I.reads S.north ≡ O.ImageData.outgoing O.equatorial
  out-calibration = sym (lUnit (I.reads S.north)) ∙ cong O.ImageData.outgoing O.complete
  module Out = Outgoing.Pasting (cong M.f) (Source.leg-mark true)
    (I.reads S.north) (O.ImageData.outgoing O.equatorial) common
    out-source out-calibration using (tail)

  source : cong (cong Source.core) (C.reflected-mark false) ∙ Source.leg-mark true
    ≡ Source.incoming ∙ P.reflected-mark S.south
  source t j = SrcImage.face t j SyntheticGeometry.BS3.Selected.SquareRebaseInterchange.incoming
  calibration = R.reflected S.south ∙ cong F.ImageData.incoming F.complete
  reader = cong (cong (cong M.f) (P.reflected-mark S.south) ∙_) (rUnit (I.reads S.north))
    ∙ calibration ∙ lUnit (F.ImageData.incoming F.equatorial)
  module In = Tail.Diagram (cong M.f)
    (cong (cong Source.core) (C.reflected-mark false)) (P.reflected-mark S.south)
    Source.incoming (Source.leg-mark true) (I.reads S.north)
    (F.ImageData.incoming F.equatorial) source reader using (tail)
  module Bridge = Shared.Reading marked common using (whisker; phi; read; finish)

  bridge : Bridge.whisker (Out.tail i1) ≡ In.tail i1
  bridge = sym (cong Bridge.whisker Out.tail) ∙ Bridge.phi raw ∙ In.tail

  module At (gauge : raw ≡ common) where
    module Read = Shared.Reading.Gauge marked common raw gauge Out.tail In.tail
      using (outgoing; incoming; factor; readback)
