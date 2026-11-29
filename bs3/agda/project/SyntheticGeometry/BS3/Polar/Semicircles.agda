{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.Semicircles where

-- Signed semicircles produce a universal polar class.  The dependence
-- on an equatorial anchor disappears through the proved setness of
-- pointed equivalences between the actual truncated suspensions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∣_∣ₕ; isOfHLevelTrunc)
open import Cubical.HITs.Susp
import Cubical.HITs.Join as Join
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.CircleTruncation
open import SyntheticGeometry.BS3.Polar.Base

module Signed (T : TwoPointSets) (C : Type₀) (circle : CircleModel C)
  (a : C → C) (chart : (y : C) → C ≃ Susp (T .fst))
  (at-north : (y : C) → chart y .fst y ≡ north)
  (at-south : (y : C) → chart y .fst (a y) ≡ south) where

  Cap∙ : Pointed₀
  Cap∙ = Coefficient C , coefficient-point C

  Coeff∙ : Pointed₀
  Coeff∙ = polar-coeff T , polar-point T

  signs-at : (y : C) → Cap∙ ≃∙ Coeff∙
  signs-at y = isoToEquiv
    (Trunc.mapCompIso (IsoType→IsoSusp (equivToIso (chart y)))) , refl

  set-signs : isSet (Cap∙ ≃∙ Coeff∙)
  set-signs = pointed-equivalences-set Cap∙ Coeff∙
    (coefficient-connected C circle) (isOfHLevelTrunc 4)

  signs-from-class : Trunc.∥ C ∥ 2 → Cap∙ ≃∙ Coeff∙
  signs-from-class = Trunc.rec set-signs signs-at

  common-signs : Cap∙ ≃∙ Coeff∙
  common-signs = signs-from-class (circle-connected C circle .fst)

  common-at : (y : C) → common-signs ≡ signs-at y
  common-at y = cong signs-from-class (circle-connected C circle .snd ∣ y ∣ₕ)

  polar-semicircle-class : polar-base
  polar-semicircle-class = T , common-signs .fst .fst ∣ south ∣ₕ

  read-meridian : (E : Cap∙ ≃∙ Coeff∙) (y : C)
    → polar-point T ≡ E .fst .fst ∣ south ∣ₕ
  read-meridian E y = sym (E .snd) ∙ cong (E .fst .fst) (meridian C y)

  polar-semicircle-chart : C ≃ polar-circle polar-semicircle-class
  polar-semicircle-chart = compEquiv (equator-at-poles C circle)
    (compEquiv (congEquiv (common-signs .fst))
      (compPathlEquiv (sym (common-signs .snd))))

  chart-readback : (y : C) → polar-semicircle-chart .fst y ≡ read-meridian common-signs y
  chart-readback y = refl

  chart-meridian : (v y : C)
    → read-meridian (signs-at v) y ≡ meridian (polar-origin T) (chart v .fst y)
  chart-meridian v y = sym (lUnit _) ∙ meridian-natural (chart v .fst) y

  halfturn-crosses : polar-halfturn T ∙ meridian (polar-origin T) north
    ≡ meridian (polar-origin T) south
  halfturn-crosses = sym (assoc p (sym q) q)
    ∙ cong (p ∙_) (lCancel q) ∙ sym (rUnit p)
    where
    p = meridian (polar-origin T) south
    q = meridian (polar-origin T) north

  private
    crosses-at : (y : C)
      → polar-halfturn T ∙ read-meridian (signs-at y) y
        ≡ read-meridian (signs-at y) (a y)
    crosses-at y = cong (polar-halfturn T ∙_)
      (chart-meridian y y ∙ cong (meridian (polar-origin T)) (at-north y))
      ∙ halfturn-crosses
      ∙ sym (chart-meridian y (a y) ∙ cong (meridian (polar-origin T)) (at-south y))

  polar-semicircle-antipode : (y : C)
    → polar-halfturn T ∙ polar-semicircle-chart .fst y
      ≡ polar-semicircle-chart .fst (a y)
  polar-semicircle-antipode y = subst
    (λ E → polar-halfturn T ∙ read-meridian E y ≡ read-meridian E (a y))
    (sym (common-at y)) (crosses-at y)

  polar-semicircle-sphere : Join.join (T .fst) C ≃ polar-sphere polar-semicircle-class
  polar-semicircle-sphere = isoToEquiv
    (Join.Iso→joinIso (idIso {A = T .fst}) (equivToIso polar-semicircle-chart))

  polar-semicircle-sphere-antipode : (z : Join.join (T .fst) C)
    → polar-semicircle-sphere .fst (Join.join→ (polar-swap T .fst) a z)
      ≡ polar-antipode polar-semicircle-class (polar-semicircle-sphere .fst z)
  polar-semicircle-sphere-antipode (Join.inl s) = refl
  polar-semicircle-sphere-antipode (Join.inr y) = cong Join.inr (sym (polar-semicircle-antipode y))
  polar-semicircle-sphere-antipode (Join.push s y i) j =
    Join.push (polar-swap T .fst s) (polar-semicircle-antipode y (~ j)) i
