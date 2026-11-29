{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=32 #-}
module SyntheticGeometry.BS3.Selected.PoleCompatibilityWord where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.CarrierNorthScalarTargetWord as North
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarTargetWord as South
import SyntheticGeometry.BS3.Selected.PoleCompatibilityRaw as Raw

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module N = North.Reading.At input A B e k
  module S = South.Reading.At input A B e k
  module R = Raw.Motion input B k

  top : N.word T.top ≡ S.word T.top
  top = cong (N.W.word T.top) R.top

  bottom : N.word T.bottom ≡ S.word T.bottom
  bottom = cong (N.W.word T.bottom) R.bottom
