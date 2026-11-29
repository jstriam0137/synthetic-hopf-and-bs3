{-# OPTIONS --safe --cubical #-}
module Hopf.Spheres.MeridianCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport using (transportTransport⁻)
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import Hopf.Spheres.Index using (AlgebraCase; Sphere)
import Hopf.Spheres.Assembly as Assembly

module At (a : AlgebraCase) (e : Sphere a)
  (left : (x : Sphere a) → isEquiv (Assembly.raw a x))
  (right : (y : Sphere a) → isEquiv (λ x → Assembly.raw a x y)) where
  module A = Assembly.At a e left right
  pole = equivFun A.Endpoint.F.baseEquiv
  northRead : (y : Sphere a) → equivFun A.northChart (A.enterNorth y) ≡ y
  northRead = transportTransport⁻ (A.Meridian.poleType north)
  southRead : (y : Sphere a) → equivFun A.southChart (A.enterSouth y) ≡ y
  southRead = transportTransport⁻ (A.Meridian.poleType south)
  clutching : (x y : Sphere a) →
    equivFun A.southChart (subst A.family (cong pole (merid x)) (A.enterNorth y)) ≡ A.multiply y x
  clutching x y = cong (equivFun A.southChart) (A.meridianTransport x y) ∙ southRead (A.multiply y x)
