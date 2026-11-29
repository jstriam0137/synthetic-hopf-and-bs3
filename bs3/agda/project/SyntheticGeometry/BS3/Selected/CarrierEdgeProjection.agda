{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierEdgeProjection where

-- Exact projections of the retained complete carrier comparison onto
-- its two moving pair edges.  The final column-gluing phase has constant
-- edges, but its functorial composition witnesses are retained here.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.OuterColumns as O

module Motion (input : Signed.Info not) (B : Type₀) (k : B) where
  module F = Fixed.Motion input B k

  module At (q : F.D.K) where
    out : F.Relative → _
    out d = O.pair (F.Shape.outgoing (d .fst q .fst) true)
      (F.Shape.outgoing (d .fst q .fst) false)
    inc : F.Relative → _
    inc d = sym (O.pair (F.Shape.incoming (d .fst q .fst) true)
      (F.Shape.incoming (d .fst q .fst) false))
    out-frame : F.ObservedRelative → _
    out-frame d = d .fst q .fst .fst
    inc-frame : F.ObservedRelative → _
    inc-frame d = d .fst q .fst .snd

    out-map = O.pair-map F.E.chart
      (O.Shape.outgoing (F.D.shape q) true) (O.Shape.outgoing (F.D.shape q) false)
    inc-map = cong sym (O.pair-map F.E.chart
      (O.Shape.incoming (F.D.shape q) true) (O.Shape.incoming (F.D.shape q) false))
    out-coordinate = cong out F.source-middle
    inc-coordinate = cong inc F.source-middle
    inc-last = cong inc F.middle-disk

    private
      end = sym (cong F.pack (F.P.full-restriction k))
      out-reading : cong out F.full-reading ≡ out-coordinate
      out-reading = congFunct out F.source-middle (F.middle-disk ∙ end)
        ∙ cong (out-coordinate ∙_)
          (congFunct out F.middle-disk end ∙ sym (rUnit refl))
        ∙ sym (rUnit out-coordinate)
      inc-reading : cong inc F.full-reading ≡ inc-coordinate ∙ inc-last
      inc-reading = congFunct inc F.source-middle (F.middle-disk ∙ end)
        ∙ cong (inc-coordinate ∙_)
          (congFunct inc F.middle-disk end ∙ sym (rUnit inc-last))

    outgoing : F.At.outgoing q ≡ out-map ∙ out-coordinate
    outgoing = congFunct out-frame F.complete-map-naturality F.full-observation
      ∙ cong (out-map ∙_) out-reading

    incoming : F.At.incoming q ≡ inc-map ∙ inc-coordinate ∙ inc-last
    incoming = congFunct inc-frame F.complete-map-naturality F.full-observation
      ∙ cong (inc-map ∙_) inc-reading
