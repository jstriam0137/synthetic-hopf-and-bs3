{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblyRoutes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthRoutes as North
import SyntheticGeometry.BS3.Selected.CarrierSouthRoutes as South
import SyntheticGeometry.BS3.Selected.CarrierProfileCriterion as Criterion
import SyntheticGeometry.BS3.Selected.NormalizePoleCaps as Caps
import SyntheticGeometry.BS3.Selected.CarrierCapCalibration as Cap
import SyntheticGeometry.BS3.Selected.BRLongitudePanel as BR
import SyntheticGeometry.BS3.Selected.EulerUniformSpecialization as Actual

module At (k : Real) where
  module N = North.Reading Signed.literal-input Real Real (idEquiv Real) k using (left; right)
  module SN = North.Selected k using (pointwise; caps; module I; module M; module N)
  module T = South.Reading Signed.literal-input Real Real (idEquiv Real) k using (left; right)
  module ST = South.Selected k using (pointwise; caps; module I; module M; module N)

  north : N.left ≡ N.right → Criterion.Concrete.cell-image k S.north ≡ Caps.Reading.image-north k
  north h = SN.pointwise ∙ cong (λ r →
      (transportRefl (SN.I.image .fst S.north) ∙ SN.M.image-cell S.north ∙ r) ∙ SN.N.to-north) h
    ∙ sym SN.caps

  south : T.left ≡ T.right → Criterion.Concrete.cell-image k S.south ≡ Caps.Reading.image-south k
  south h = ST.pointwise ∙ cong (λ r →
      (transportRefl (ST.I.image .fst S.south) ∙ ST.M.image-cell S.south ∙ r) ∙ ST.N.to-south) h
    ∙ sym ST.caps

profile : ((k : Real) → At.N.left k ≡ At.N.right k)
  → ((k : Real) → At.T.left k ≡ At.T.right k)
  → BR.marked ≡ Actual.actual-longitude
profile n s = Cap.Calibrated.profile (λ k → At.north k (n k)) (λ k → At.south k (s k))
