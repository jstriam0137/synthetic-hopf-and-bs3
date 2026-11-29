{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthFrameImage where

-- At the north pole, retain the two read2 gauges together with the
-- complete raw-square image proof while replacing the actual carrier
-- frame path by its exact equatorial naturality path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not; true; false)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierEquatorNormalization as Equator
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module M = Image.Reading input A B e k
  module I = Induced.Reading input A B e k
  module Q = Equator.Motion.At input B k true
  module L = M.L
  module N = M.N

  out = M.At.out S.north
  last = M.At.last S.north
  raw = R.map-square M.f (M.Source.raw S.north)

  record ImageData : Type₀ where
    field
      outgoing : cong M.f (M.Source.leg S.north) ≡ S.merid S.north
      incoming : cong M.f (sym (M.Source.incoming S.north)) ≡ S.merid S.south
      cell : E.change (M.At.north S.north) (M.At.south S.north) outgoing incoming raw
        ≡ M.At.native S.north

  read : Q.Reading → ImageData
  read d .ImageData.outgoing = cong (cong L.read2) (Q.Reading.outgoing d) ∙ out
  read d .ImageData.incoming =
    cong (cong L.read2) (Q.Reading.incoming d ∙ N.reflected (J.inl true)) ∙ last
  read d .ImageData.cell = sym
      (cong (E.change (L.edge (J.inl true)) (L.edge (J.inl false)) out last)
        (E.map-change L.read2 N.north N.south (Q.Reading.outgoing d)
          (Q.Reading.incoming d ∙ N.reflected (J.inl true))
          (R.map-square M.F.E.chart (M.Source.raw S.north)))
      ∙ E.compose-change (cong (cong L.read2) N.north) (cong (cong L.read2) N.south)
        (cong (cong L.read2) (Q.Reading.outgoing d))
        (cong (cong L.read2) (Q.Reading.incoming d ∙ N.reflected (J.inl true)))
        (L.edge (J.inl true)) (L.edge (J.inl false)) out last raw)
    ∙ cong (E.mapped L.read2 (L.edge (J.inl true)) (L.edge (J.inl false)) out last)
      (Q.Reading.cell d)

  actual : ImageData
  actual = read Q.actual
  equatorial : ImageData
  equatorial = read Q.equatorial
  actual-outgoing : ImageData.outgoing actual ≡ I.reads S.north
  actual-outgoing = refl
  actual-incoming : ImageData.incoming actual ≡ M.At.incoming S.north
  actual-incoming = refl
  actual-cell : ImageData.cell actual ≡ M.At.raw-image S.north
  actual-cell = refl
  complete : actual ≡ equatorial
  complete = cong read Q.complete
