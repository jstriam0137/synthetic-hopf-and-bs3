{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthRoutes where

-- The actual north image and cap projection share their initial reader
-- and final longitude path. Their residual equality is not asserted here.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthImageRoute as Image
import SyntheticGeometry.BS3.Selected.CarrierNorthCapRoute as Cap
import SyntheticGeometry.BS3.Selected.CarrierNorthSelectedCapRoute as SelectedCap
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
  module N = Native.Selected using (to-north)
  module I = L.I using (image)
  module M = L.M using (image-cell)

  pointwise : Criterion.Concrete.cell-image k S.north
    ≡ (transportRefl (I.image .fst S.north) ∙ M.image-cell S.north ∙ L.route) ∙ N.to-north
  pointwise = cong (_∙ N.to-north) L.pointwise
  caps = R.caps
