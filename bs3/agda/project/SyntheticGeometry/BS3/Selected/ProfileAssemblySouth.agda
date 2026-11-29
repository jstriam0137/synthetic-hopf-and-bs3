{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblySouth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.ProfileAssemblySouthCommonImageRoute as Left
import SyntheticGeometry.BS3.Selected.ProfileAssemblySouthCommonCapRoute as Right
import SyntheticGeometry.BS3.Selected.ProfileAssemblySouthCoreAdjustedImage as Core
import SyntheticGeometry.BS3.Selected.ProfileAssemblySouthPlaneAdjustedImage as Plane
import SyntheticGeometry.BS3.Selected.ProfileAssemblySouthTarget as Basis

module At (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module T = Basis.At input A B e k using (d; c; Face; images)
  module L = Left.Reading input A B e k using (prefix; comparison; module R)
  module R = Right.Reading input A B e k using (comparison; module R)

  compare : T.Face → L.R.route ≡ R.R.route
  compare h = L.comparison
    ∙ cong (L.prefix ∙_)
      (Core.exact input A B e k T.d T.c ∙ T.images h ∙ sym (Plane.exact input A B e k))
    ∙ sym R.comparison
