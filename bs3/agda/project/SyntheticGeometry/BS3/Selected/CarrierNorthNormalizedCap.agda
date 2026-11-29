{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthNormalizedCap where

-- Concrete normal form for the north square projection of the full
-- normalized cap-data comparison.  All normalization transport is
-- isolated as the explicit initial transportRefl path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCommonCaps as Common
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.NormalizePoleCaps as Normalized
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.CarrierDirectLongitude as Direct
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.TwoPoleCapSquares as Squares
import SyntheticGeometry.BS3.Selected.TransportReflNaturality as Return
import SyntheticGeometry.BS3.Selected.NormalizePoleCapProjection as Projection
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T

module Reading (k : Real) where
  module C = Common.Reading Signed.literal-input Real Real (idEquiv Real) k
  module I = Induced.Reading Signed.literal-input Real Real (idEquiv Real) k
  module N = Native.Selected
  module P = Normalized.Reading k

  cell : Normalized.Data Real → Canonical.SquareAt S.north
  cell c = c .fst .fst
  common-path = cong cell C.complete-image
  native-path = cong cell N.from-common
  plain-image : I.image .fst S.north ≡ Direct.direct S.north
  plain-image = common-path ∙ native-path

  normal-form : P.image-north
    ≡ transportRefl (I.image .fst S.north) ∙ plain-image
  normal-form = Projection.Comparison.north
    (T.extract {z = I.observation} I.image) N.N.C.caps N.caps
    C.complete-image N.from-common
