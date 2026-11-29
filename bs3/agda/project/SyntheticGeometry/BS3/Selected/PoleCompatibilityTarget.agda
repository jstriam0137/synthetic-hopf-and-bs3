{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=32 #-}
module SyntheticGeometry.BS3.Selected.PoleCompatibilityTarget where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierTargetEndpointCorrections as Corrections
import SyntheticGeometry.BS3.Selected.CarrierNorthScalarTargetBeta as North
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarTargetBeta as South
import SyntheticGeometry.BS3.Selected.PoleCompatibilityWord as Word

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  private
    module C = Corrections.Reading input A B e k using (north-top; north-bottom; south-top; south-bottom)
    module N = North.Reading input A B e k using (top; bottom)
    module S = South.Reading input A B e k using (top; bottom)
    module W = Word.Reading input A B e k using (top; bottom)
  top : C.north-top ≡ C.south-top
  top = N.top ∙ W.top ∙ sym S.top
  bottom : C.north-bottom ≡ C.south-bottom
  bottom = N.bottom ∙ W.bottom ∙ sym S.bottom
