{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierEquatorGaugeContraction where

-- Contract the entire based-edge reader. Its literal constant phases
-- and its initial canonical pole cap remain coherent throughout. At
-- the terminal reader, the exact projection word is the checked unit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.BasedPathGauge as Gauge
import SyntheticGeometry.BS3.Selected.BasedGaugeWordUnits as Units

module Motion (input : Signed.Info not) (B : Type₀) (k : B) where
  module F = Fixed.Motion input B k
    using (ObservedRelative; Relative; observe; reference; observe-relative;
      mapped; complete-map-naturality; full-observation; full-image;
      full-reading; source-middle; middle-disk; pack; module P)

  Edge : Type₀
  Edge = J.inl true ≡ J.inl {B = J.join Bool B} false

  module At (b : Bool) where
    out-base = F.observe (F.reference b) .fst .fst
    inc-base = F.observe (F.reference b) .fst .snd
    module Out = Gauge.Construction out-base
    module Inc = Gauge.Construction inc-base

    out₀ : F.ObservedRelative → Out.Based
    out₀ d .fst = d .fst (J.inl b) .fst .fst
    out₀ d .snd j = d .snd b j .fst .fst
    inc₀ : F.ObservedRelative → Inc.Based
    inc₀ d .fst = d .fst (J.inl b) .fst .snd
    inc₀ d .snd j = d .snd b j .fst .snd

    module Stage (h : I) where
      out : F.ObservedRelative → Out.Based
      out d = Out.canonical (out₀ d) h
      inc : F.ObservedRelative → Inc.Based
      inc d = Inc.canonical (inc₀ d) h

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
  

      out-edge : F.ObservedRelative → Edge
      out-edge d = fst (out d)
      inc-edge : F.ObservedRelative → Edge
      inc-edge d = fst (inc d)
      out-read-edge : F.Relative → Edge
      out-read-edge d = fst (out-read d)
      inc-read-edge : F.Relative → Edge
      inc-read-edge d = fst (inc-read d)

      out-coordinate-edge = cong out-read-edge F.source-middle
      inc-coordinate-edge = cong inc-read-edge F.source-middle
      inc-last-edge = cong inc-read-edge F.middle-disk
      out-map-edge = snd (out F.mapped)
      inc-map-edge = snd (inc F.mapped)

      out-reading-edge : cong out-read-edge F.full-reading ≡ out-coordinate-edge
      out-reading-edge = congFunct out-read-edge F.source-middle (F.middle-disk ∙ end)
        ∙ cong (out-coordinate-edge ∙_)
          (congFunct out-read-edge F.middle-disk end ∙ sym (rUnit refl))
        ∙ sym (rUnit out-coordinate-edge)
      inc-reading-edge : cong inc-read-edge F.full-reading
        ≡ inc-coordinate-edge ∙ inc-last-edge
      inc-reading-edge = congFunct inc-read-edge F.source-middle (F.middle-disk ∙ end)
        ∙ cong (inc-coordinate-edge ∙_)
          (congFunct inc-read-edge F.middle-disk end ∙ sym (rUnit inc-last-edge))

      out-calculation-edge : cong out-edge F.full-image
        ≡ out-map-edge ∙ out-coordinate-edge
      out-calculation-edge = congFunct out-edge F.complete-map-naturality F.full-observation
        ∙ cong (out-map-edge ∙_) out-reading-edge
      inc-calculation-edge : cong inc-edge F.full-image
        ≡ inc-map-edge ∙ inc-coordinate-edge ∙ inc-last-edge
      inc-calculation-edge = congFunct inc-edge F.complete-map-naturality F.full-observation
        ∙ cong (inc-map-edge ∙_) inc-reading-edge

      out-unit-edge : cong out-edge F.full-image ≡ out-map-edge
      out-unit-edge = out-calculation-edge ∙ sym (rUnit out-map-edge)
      inc-unit-edge : cong inc-edge F.full-image ≡ inc-map-edge
      inc-unit-edge = inc-calculation-edge
        ∙ cong (inc-map-edge ∙_) (sym (rUnit refl))
        ∙ sym (rUnit inc-map-edge)

      OutStatement : Type₀
      OutStatement = cong (cong fst) out-unit ≡ out-unit-edge
      IncStatement : Type₀
      IncStatement = cong (cong fst) inc-unit ≡ inc-unit-edge

    outgoing : Stage.OutStatement i0
    outgoing = transport (λ h → Stage.OutStatement (~ h))
      (Units.Projection.outgoing out-base)

    incoming : Stage.IncStatement i0
    incoming = transport (λ h → Stage.IncStatement (~ h))
      (Units.Projection.incoming inc-base)
