{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthSelectedCapRoute where

-- Append the prescribed selected longitude path to the checked cap route.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthCapRoute as Route
import SyntheticGeometry.BS3.Selected.CarrierSouthNormalizedCap as Cap
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.CarrierNativeCapProjection as NativeProjection
import SyntheticGeometry.BS3.Selected.NormalizePoleCaps as Normalized
import SyntheticGeometry.BS3.Selected.PathRouteFactor as Factor

module Selected (k : Real) where
  module R = Route.Reading Signed.literal-input Real Real (idEquiv Real) k
  module C = Cap.Reading k
  module N = Native.Selected

  caps : Normalized.Reading.image-south k
    ≡ (transportRefl (R.I.image .fst S.south) ∙ R.M.image-cell S.south ∙ R.route) ∙ N.to-south
  caps = Factor.finish (transportRefl (R.I.image .fst S.south))
    C.common-path (cong C.cell N.N.from-common) N.to-south
    C.native-path (Normalized.Reading.image-south k)
    (transportRefl (R.I.image .fst S.south) ∙ R.M.image-cell S.south ∙ R.route)
    C.normal-form NativeProjection.Selected.south R.caps
