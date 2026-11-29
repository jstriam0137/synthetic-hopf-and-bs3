{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierProfile where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.BRLongitudePanel as BR
import SyntheticGeometry.BS3.Selected.EulerUniformSpecialization as Actual
import SyntheticGeometry.BS3.Selected.ProfileAssemblyFinite as Finite
import SyntheticGeometry.BS3.Selected.IncomingTargetNorthBinding as North
import SyntheticGeometry.BS3.Selected.IncomingTargetSouthBinding as South

profile : BR.marked ≡ Actual.actual-longitude
profile = Finite.profile
  (North.Reading.closed Signed.literal-input Real (idEquiv Real))
  (South.Reading.closed Signed.literal-input Real (idEquiv Real))
