{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberCohomologyExact where

-- Exactness for the actual pointed cofiber quotient, with the actual
-- supplied nullhomotopy retained when constructing representatives.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.HITs.Pushout.Base using (push)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRedGr; coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)

private
  variable
    ℓ ℓ' : Level

module Functor (G : AbGroup ℓ') (d : ℕ) where

  compose : {A B C : Pointed ℓ} (f : A →∙ B) (g : B →∙ C)
    (x : coHomRed d G C)
    → coHomFun∙ d f (coHomFun∙ d g x) ≡ coHomFun∙ d (g ∘∙ f) x
  compose f g = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ h → cong ST.∣_∣₂ (∘∙-assoc h g f))

  homotopy : {A B : Pointed ℓ} (f g : A →∙ B)
    → ((a : typ A) → f .fst a ≡ g .fst a)
    → (x : coHomRed d G B) → coHomFun∙ d f x ≡ coHomFun∙ d g x
  homotopy f g paths = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ h → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d)
      (funExt λ a → cong (h .fst) (paths a))))

  identity : (A : Pointed ℓ) (x : coHomRed d G A)
    → coHomFun∙ d (idfun∙ A) x ≡ x
  identity A = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ h → cong ST.∣_∣₂ (∘∙-idˡ h))

  constant : (A B : Pointed ℓ) (x : coHomRed d G B)
    → coHomFun∙ d (const∙ A B) x ≡ 0ₕ∙ d
  constant A B = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ h → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d)
      (funExt λ _ → h .snd)))

module Exact {A B : Pointed ℓ} (f : A →∙ B) (G : AbGroup ℓ) (d : ℕ) where
  module C = PointedArrow f

  restriction : AbGroupHom (coHomRedGr d G B) (coHomRedGr d G A)
  restriction = coHomHom∙ d f

  quotient-pullback : AbGroupHom (coHomRedGr d G C.Cofiber) (coHomRedGr d G B)
  quotient-pullback = coHomHom∙ d C.quotient

  composite-zero : (x : coHomRed d G C.Cofiber)
    → restriction .fst (quotient-pullback .fst x) ≡ 0ₕ∙ d
  composite-zero = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ h → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d)
      (funExt λ a → cong (h .fst) (sym (push a)) ∙ h .snd)))

  kernel-to-image : (x : coHomRed d G B)
    → isInKer restriction x → isInIm quotient-pullback x
  kernel-to-image = ST.elim (λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁)
    (λ h zero-class → PT.map
      (λ null → ST.∣ C.specified-extension h null ∣₂ ,
        cong ST.∣_∣₂ (C.specified-extension-codomain h null))
      (Iso.fun ST.PathIdTrunc₀Iso zero-class))

  image-to-kernel : (x : coHomRed d G B)
    → isInIm quotient-pullback x → isInKer restriction x
  image-to-kernel x = PT.rec (ST.squash₂ _ _)
    (λ { (y , image) → sym (cong (restriction .fst) image) ∙ composite-zero y })

  surjective-quotient-zero-restriction : isSurjective quotient-pullback
    → (x : coHomRed d G B) → restriction .fst x ≡ 0ₕ∙ d
  surjective-quotient-zero-restriction onto x = image-to-kernel x (onto x)

  zero-restriction-surjective-quotient : ((x : coHomRed d G B) → restriction .fst x ≡ 0ₕ∙ d)
    → isSurjective quotient-pullback
  zero-restriction-surjective-quotient vanish x = kernel-to-image x (vanish x)
