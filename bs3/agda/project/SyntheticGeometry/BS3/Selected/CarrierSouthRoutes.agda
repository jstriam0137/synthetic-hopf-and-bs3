{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthRoutes where

-- The actual south image and cap projection share their initial reader
-- and final longitude path. Their residual equality is not asserted here.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthImageRoute as Image
import SyntheticGeometry.BS3.Selected.CarrierSouthCapRoute as Cap
import SyntheticGeometry.BS3.Selected.CarrierSouthSelectedCapRoute as SelectedCap
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.CarrierProfileCriterion as Criterion

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module L = Image.Reading input A B e k using (Cell; start; finish; inner; route; pointwise)
  module R = Cap.Reading input A B e k using (route; caps)
  open L public using (Cell; start; finish; inner)
  left : start ≡ finish
  left = L.route
  right : start ≡ finish
  right = R.route
  pointwise = L.pointwise
  caps = R.caps

module Selected (k : Real) where
  module L = Image.Reading Signed.literal-input Real Real (idEquiv Real) k
    using (route; pointwise; module I; module M)
  module R = SelectedCap.Selected k using (caps)
  module N = Native.Selected using (to-south)
  module I = L.I using (image)
  module M = L.M using (image-cell)

  pointwise : Criterion.Concrete.cell-image k S.south
    ≡ (transportRefl (I.image .fst S.south) ∙ M.image-cell S.south ∙ L.route) ∙ N.to-south
  pointwise = cong (_∙ N.to-south) L.pointwise
  caps = R.caps
