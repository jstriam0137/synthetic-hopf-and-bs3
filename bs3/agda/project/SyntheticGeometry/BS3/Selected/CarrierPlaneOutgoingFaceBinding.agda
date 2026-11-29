{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierPlaneOutgoingFaceBinding where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPlaneOutgoingFaceData as Data
import SyntheticGeometry.BS3.Selected.CarrierNorthPlaneAdjustedData as North
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneAdjustedData as South
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  north : cong (cong (λ frame → frame T.outgoing))
      (North.Reading.Image.face input A B e k) ≡ Data.Reading.original input A B e true
  north = refl
  south : cong (cong (λ frame → frame T.outgoing))
      (South.Reading.Image.face input A B e k) ≡ Data.Reading.original input A B e false
  south = refl
