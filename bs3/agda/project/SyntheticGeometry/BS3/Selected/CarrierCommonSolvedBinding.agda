{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierCommonSolvedBinding where

-- The production pair and whole common-cap comparison are exactly the
-- separately checked H-aware solutions and full reconstruction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCommonCaps as Common
import SyntheticGeometry.BS3.Selected.CarrierOutgoingSolutions as Solutions
import SyntheticGeometry.BS3.Selected.CarrierSolvedCommonCaps as Candidate

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module C = Common.Reading input A B e k
    using (core-gauge; marking-comparison; complete-image)
  module S = Solutions.Reading input A B e k using (gauge)
  module R = Candidate.Reading.Complete input A B e k
    using (marking-comparison; complete-image)
  north : C.core-gauge true ≡ S.gauge true
  north = refl
  south : C.core-gauge false ≡ S.gauge false
  south = refl
  marking : C.marking-comparison ≡ R.marking-comparison
  marking = refl
  complete : C.complete-image ≡ R.complete-image
  complete = refl
