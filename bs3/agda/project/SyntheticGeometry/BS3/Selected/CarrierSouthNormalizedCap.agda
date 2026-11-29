{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthNormalizedCap where

-- Put the complete normalized south-cap square projection in a concrete
-- form whose only leading normalization is its transportRefl path.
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

  cell : Normalized.Data Real → Canonical.SquareAt S.south
  cell c = c .snd .fst
  common-path = cong cell C.complete-image
  native-path = cong cell N.from-common
  plain-image : I.image .fst S.south ≡ Direct.direct S.south
  plain-image = common-path ∙ native-path

  normal-form : P.image-south
    ≡ transportRefl (I.image .fst S.south) ∙ plain-image
  normal-form = Projection.Comparison.south
    (T.extract {z = I.observation} I.image) N.N.C.caps N.caps
    C.complete-image N.from-common
