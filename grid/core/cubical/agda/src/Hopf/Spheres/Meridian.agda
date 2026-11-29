{-# OPTIONS --safe --cubical #-}
module Hopf.Spheres.Meridian where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (ua-gluePt)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
import Hopf.Homotopy.NormalizedHopf as Hopf

module Construction (n : ℕ) (A : Pointed₀) (raw : typ A → typ A → typ A)
  (left : (x : typ A) → isEquiv (raw x))
  (right : (x : typ A) → isEquiv (λ y → raw y x)) (sphere : typ A ≃ S₊ n) where
  module E = Hopf.Construction n A raw left right sphere
  open E.F using (baseEquiv; family)
  poleType : (z : Susp (typ A)) → family (equivFun baseEquiv z) ≡ E.F.H.family z
  poleType z = cong E.F.H.family (retEq baseEquiv z)

  enterNorth : typ A → family (equivFun baseEquiv north)
  enterNorth = transport (sym (poleType north))
  enterSouth : typ A → family (equivFun baseEquiv south)
  enterSouth = transport (sym (poleType south))

  meridianLift : (x y : typ A) → PathP (λ i → family (equivFun baseEquiv (merid x i)))
    (enterNorth y) (enterSouth (E.multiply y x))
  meridianLift x y i = transport (sym (poleType (merid x i))) (ua-gluePt (E.F.H.μ-eq x) i y)

  meridianTransport : (x y : typ A) →
    subst family (cong (equivFun baseEquiv) (merid x)) (enterNorth y) ≡ enterSouth (E.multiply y x)
  meridianTransport x y = fromPathP (meridianLift x y)
