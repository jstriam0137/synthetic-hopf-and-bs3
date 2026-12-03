{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalAxisCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Smash
import HopfInvariantOne.Geometry.SphereExternalCoefficient as Product
import HopfInvariantOne.Continuation.SphericalCupTest as Cup

module At {A B : Pointed₀} (f : A →∙ B) (i q : ℕ) where
  private
    p = 2 + i
    S = S₊∙ p
    Q = PointedArrow.Cofiber f
    Z = PointedArrow.Cofiber (idfun∙ S ⋀→∙ f)
    module C = Cup.At Q Z i q (Smash.Right.equivalence S f)
  open C public using (decode; expand)
  module Along (y : S₊∙ q →∙ Q) = C.Along y (Product.At.orientation p q) using (form; computes)
