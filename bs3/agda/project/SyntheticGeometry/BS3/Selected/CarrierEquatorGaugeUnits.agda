{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierEquatorGaugeUnits where

-- Lift the exact pole reading and its calibration together.  All three
-- coordinate/gluing phases have constant whole based-edge images at a
-- pole. Their literal congFunct/unit calculations are retained before
-- the complete based-edge comparison is projected.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.CarrierEdgeProjection as Edge
import SyntheticGeometry.BS3.Selected.BasedPathGauge as Gauge
import SyntheticGeometry.BS3.Selected.BasedPathGaugeNaturality as Natural
import SyntheticGeometry.BS3.Selected.CarrierEquatorGaugeContraction as Contraction

module Motion (input : Signed.Info not) (B : Type₀) (k : B) where
  module F = Fixed.Motion input B k
    using (ObservedRelative; Relative; observe; reference; observe-relative;
      mapped; global; complete-map-naturality; full-observation; full-image;
      full-reading; source-middle; middle-disk; pack; module P;
      equator-outgoing; equator-incoming)
  module E = Edge.Motion input B k using (module At)

  module At (b : Bool) where
    module Raw = Gauge.Construction (F.observe (F.reference b))
    module Out = Gauge.Construction (F.observe (F.reference b) .fst .fst)
    module Inc = Gauge.Construction (F.observe (F.reference b) .fst .snd)

    raw : F.ObservedRelative → Raw.Based
    raw d = d .fst (J.inl b) , d .snd b

    raw-path : raw F.mapped ≡ Raw.centre
    raw-path = cong raw F.full-image

    out : F.ObservedRelative → Out.Based
    out d .fst = d .fst (J.inl b) .fst .fst
    out d .snd j = d .snd b j .fst .fst
    inc : F.ObservedRelative → Inc.Based
    inc d .fst = d .fst (J.inl b) .fst .snd
    inc d .snd j = d .snd b j .fst .snd

    out-read : F.Relative → Out.Based
    out-read d = out (F.observe-relative d)
    inc-read : F.Relative → Inc.Based
    inc-read d = inc (F.observe-relative d)

    end = sym (cong F.pack (F.P.full-restriction k))
    out-coordinate = cong out-read F.source-middle
    inc-coordinate = cong inc-read F.source-middle
    inc-last = cong inc-read F.middle-disk

    out-reading : cong out-read F.full-reading ≡ out-coordinate
    out-reading = congFunct out-read F.source-middle (F.middle-disk ∙ end)
      ∙ cong (out-coordinate ∙_)
        (congFunct out-read F.middle-disk end ∙ sym (rUnit refl))
      ∙ sym (rUnit out-coordinate)

    inc-reading : cong inc-read F.full-reading ≡ inc-coordinate ∙ inc-last
    inc-reading = congFunct inc-read F.source-middle (F.middle-disk ∙ end)
      ∙ cong (inc-coordinate ∙_)
        (congFunct inc-read F.middle-disk end ∙ sym (rUnit inc-last))

    out-path : out F.mapped ≡ Out.centre
    out-path = cong out F.full-image
    inc-path : inc F.mapped ≡ Inc.centre
    inc-path = cong inc F.full-image

    out-map = Out.canonical (out F.mapped)
    inc-map = Inc.canonical (inc F.mapped)

    out-calculation : out-path ≡ out-map ∙ out-coordinate
    out-calculation = congFunct out F.complete-map-naturality F.full-observation
      ∙ cong (out-map ∙_) out-reading
    inc-calculation : inc-path ≡ inc-map ∙ inc-coordinate ∙ inc-last
    inc-calculation = congFunct inc F.complete-map-naturality F.full-observation
      ∙ cong (inc-map ∙_) inc-reading

    out-unit : out-path ≡ Out.canonical (out F.mapped)
    out-unit = out-calculation ∙ sym (rUnit out-map)
    inc-unit : inc-path ≡ Inc.canonical (inc F.mapped)
    inc-unit = inc-calculation
      ∙ cong (inc-map ∙_) (sym (rUnit refl))
      ∙ sym (rUnit inc-map)

    out-original : F.equator-outgoing b ≡ Out.gauge out-path
    out-original = Natural.Mapping.natural
      (λ f → f .fst .fst) (F.observe (F.reference b)) raw-path

    out-projection : cong (cong fst) out-unit
      ≡ E.At.outgoing (J.inl b) ∙ sym (rUnit (E.At.out-map (J.inl b)))
    out-projection = Contraction.Motion.At.outgoing input B k b

    outgoing : F.equator-outgoing b
      ≡ E.At.outgoing (J.inl b) ∙ sym (rUnit (E.At.out-map (J.inl b)))
    outgoing = out-original ∙ Out.unique out-path out-unit ∙ out-projection

    inc-original : F.equator-incoming b ≡ Inc.gauge inc-path
    inc-original = Natural.Mapping.natural
      (λ f → f .fst .snd) (F.observe (F.reference b)) raw-path

    inc-projection : cong (cong fst) inc-unit
      ≡ E.At.incoming (J.inl b)
        ∙ cong (E.At.inc-map (J.inl b) ∙_) (sym (rUnit refl))
        ∙ sym (rUnit (E.At.inc-map (J.inl b)))
    inc-projection = Contraction.Motion.At.incoming input B k b

    incoming : F.equator-incoming b
      ≡ E.At.incoming (J.inl b)
        ∙ cong (E.At.inc-map (J.inl b) ∙_) (sym (rUnit refl))
        ∙ sym (rUnit (E.At.inc-map (J.inl b)))
    incoming = inc-original ∙ Inc.unique inc-path inc-unit ∙ inc-projection

  outgoing : (b : Bool) → F.equator-outgoing b
    ≡ E.At.outgoing (J.inl b) ∙ sym (rUnit (E.At.out-map (J.inl b)))
  outgoing = At.outgoing

  incoming : (b : Bool) → F.equator-incoming b
    ≡ E.At.incoming (J.inl b)
      ∙ cong (E.At.inc-map (J.inl b) ∙_) (sym (rUnit refl))
      ∙ sym (rUnit (E.At.inc-map (J.inl b)))
  incoming = At.incoming
