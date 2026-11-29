{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierEquatorNormalization where

-- Normalize the complete equator-frame equality, including the two
-- pair gauges and the proof of the full cell image.  This is the higher
-- relative information required when comparing fixed cap paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.ColumnNormalization as Normalization
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E

module Motion (input : Signed.Info not) (B : Type₀) (k : B) where
  module F = Fixed.Motion input B k
  module N = Normalization.Construction input B

  module At (b : Bool) where
    q : F.D.K
    q = J.inl b
    source : F.RawFrame
    source = F.mapped-frame q
    target : F.RawFrame
    target = F.observe (F.global .fst q)
    raw = R.map-square F.E.chart (Longitude.read (F.D.drawing q) true false)
    final = N.direct (J.inl b) (F.P.columns (J.inl b))

    record Reading : Type₀ where
      field
        outgoing : source .fst .fst ≡ target .fst .fst
        incoming : source .fst .snd ≡ target .fst .snd
        cell : E.change N.north N.south outgoing (incoming ∙ N.reflected (J.inl b)) raw
          ≡ final

    normalize : source ≡ target → Reading
    normalize h .Reading.outgoing = cong (λ f → f .fst .fst) h
    normalize h .Reading.incoming = cong (λ f → f .fst .snd) h
    normalize h .Reading.cell = sym
        (E.compose-change refl refl outgoing incoming
          N.north N.south refl (N.reflected (J.inl b)) raw
        ∙ (λ t → E.change (lUnit N.north (~ t)) (lUnit N.south (~ t))
          (rUnit outgoing (~ t)) (incoming ∙ N.reflected (J.inl b)) raw))
      ∙ cong (E.change N.north N.south refl (N.reflected (J.inl b)))
        (fromPathP (λ t → h t .snd))
      where
      outgoing = cong (λ f → f .fst .fst) h
      incoming = cong (λ f → f .fst .snd) h

    actual : Reading
    actual = normalize (F.At.frame q)
    equatorial : Reading
    equatorial = normalize (F.frame-naturality q)

    actual-cell : Reading.cell actual ≡ F.At.direct-image q
    actual-cell = refl

    complete : actual ≡ equatorial
    complete = cong normalize (F.equator-frame b)
