{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CofiberCohomologyPuppe where

-- Three consecutive exactness statements for actual cofiber cohomology.
-- Rotation is constructed on point and glue constructors, so the maps
-- below are the actual quotient, connecting map and suspension of f.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; merid; suspFun; suspFun∙)
open import Cubical.HITs.Susp.Properties using (invSusp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRedGr; coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting; connecting∙)
open import HopfInvariantOne.Geometry.CofiberRotation using (module Rotation)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Basic

private
  variable
    ℓ : Level

module CofiberTerm {A B : Pointed ℓ} (f : A →∙ B) (G : AbGroup ℓ) (d : ℕ) where
  module C = PointedArrow f
  module R = Rotation f
  module Q = PointedArrow C.quotient
  module F = Basic.Functor G d
  module E = Basic.Exact f G d
  module E' = Basic.Exact C.quotient G d

  connecting-pullback : AbGroupHom (coHomRedGr d G (Susp∙ (typ A))) (coHomRedGr d G C.Cofiber)
  connecting-pullback = coHomHom∙ d (connecting∙ (f .fst))

  rotation-pullback : coHomRed d G (Susp∙ (typ A)) → coHomRed d G Q.Cofiber
  rotation-pullback = coHomFun∙ d R.rotation-map

  inverse-pullback : coHomRed d G Q.Cofiber → coHomRed d G (Susp∙ (typ A))
  inverse-pullback = coHomFun∙ d R.inverse-map

  rotation-ret : (x : coHomRed d G (Susp∙ (typ A)))
    → inverse-pullback (rotation-pullback x) ≡ x
  rotation-ret x = F.compose R.inverse-map R.rotation-map x
    ∙ F.homotopy (R.rotation-map ∘∙ R.inverse-map) (idfun∙ (Susp∙ (typ A))) R.to-from x
    ∙ F.identity (Susp∙ (typ A)) x

  rotation-sec : (x : coHomRed d G Q.Cofiber)
    → rotation-pullback (inverse-pullback x) ≡ x
  rotation-sec x = F.compose R.rotation-map R.inverse-map x
    ∙ F.homotopy (R.inverse-map ∘∙ R.rotation-map) (idfun∙ Q.Cofiber) R.from-to x
    ∙ F.identity Q.Cofiber x

  connecting-as-quotient : (x : coHomRed d G (Susp∙ (typ A)))
    → connecting-pullback .fst x ≡ E'.quotient-pullback .fst (rotation-pullback x)
  connecting-as-quotient x =
    cong (λ h → coHomFun∙ d h x) (sym R.connecting-square)
    ∙ sym (F.compose Q.quotient R.rotation-map x)

  quotient-connecting-zero : (x : coHomRed d G (Susp∙ (typ A)))
    → E.quotient-pullback .fst (connecting-pullback .fst x) ≡ 0ₕ∙ d
  quotient-connecting-zero x = cong (E.quotient-pullback .fst) (connecting-as-quotient x)
    ∙ E'.composite-zero (rotation-pullback x)

  kernel-quotient-image-connecting : (x : coHomRed d G C.Cofiber)
    → isInKer E.quotient-pullback x → isInIm connecting-pullback x
  kernel-quotient-image-connecting x in-kernel = PT.map
    (λ { (y , equal) → inverse-pullback y ,
      connecting-as-quotient (inverse-pullback y)
        ∙ cong (E'.quotient-pullback .fst) (rotation-sec y) ∙ equal })
    (E'.kernel-to-image x in-kernel)

  image-connecting-kernel-quotient : (x : coHomRed d G C.Cofiber)
    → isInIm connecting-pullback x → isInKer E.quotient-pullback x
  image-connecting-kernel-quotient x = PT.rec (ST.squash₂ _ _)
    (λ { (y , equal) → sym (cong (E.quotient-pullback .fst) equal) ∙ quotient-connecting-zero y })

module SuspensionTerm {A B : Pointed ℓ} (f : A →∙ B) (G : AbGroup ℓ) (d : ℕ) where
  module C = PointedArrow f
  module T = CofiberTerm f G d
  module U = CofiberTerm C.quotient G d
  module F = Basic.Functor G d

  suspended-restriction : AbGroupHom (coHomRedGr d G (Susp∙ (typ B)))
    (coHomRedGr d G (Susp∙ (typ A)))
  suspended-restriction = coHomHom∙ d (suspFun∙ (f .fst))

  private
    inversion : Susp∙ (typ B) →∙ Susp∙ (typ B)
    inversion = invSusp , sym (merid (pt B))

    suspended-composite-null : (x : typ C.Cofiber)
      → suspFun (f .fst) (connecting (f .fst) x) ≡ north
    suspended-composite-null (inl tt) = refl
    suspended-composite-null (inr b) = sym (merid b)
    suspended-composite-null (push a i) j = merid (f .fst a) (i ∧ ~ j)

  connecting-suspended-zero : (x : coHomRed d G (Susp∙ (typ B)))
    → T.connecting-pullback .fst (suspended-restriction .fst x) ≡ 0ₕ∙ d
  connecting-suspended-zero x = F.compose (connecting∙ (f .fst)) (suspFun∙ (f .fst)) x
    ∙ F.homotopy (suspFun∙ (f .fst) ∘∙ connecting∙ (f .fst))
      (const∙ C.Cofiber (Susp∙ (typ B))) suspended-composite-null x
    ∙ F.constant C.Cofiber (Susp∙ (typ B)) x

  kernel-connecting-image-suspended : (x : coHomRed d G (Susp∙ (typ A)))
    → isInKer T.connecting-pullback x → isInIm suspended-restriction x
  kernel-connecting-image-suspended x zero-class = PT.map
    (λ { (y , equal) → coHomFun∙ d inversion y ,
      F.compose (suspFun∙ (f .fst)) inversion y
      ∙ F.homotopy (inversion ∘∙ suspFun∙ (f .fst))
        (connecting∙ (C.quotient .fst) ∘∙ T.R.inverse-map)
        (λ a → sym (T.R.next-connecting-from a)) y
      ∙ sym (F.compose T.R.inverse-map (connecting∙ (C.quotient .fst)) y)
      ∙ cong T.inverse-pullback equal ∙ T.rotation-ret x })
    (U.kernel-quotient-image-connecting (T.rotation-pullback x)
      (sym (T.connecting-as-quotient x) ∙ zero-class))

  image-suspended-kernel-connecting : (x : coHomRed d G (Susp∙ (typ A)))
    → isInIm suspended-restriction x → isInKer T.connecting-pullback x
  image-suspended-kernel-connecting x = PT.rec (ST.squash₂ _ _)
    (λ { (y , equal) → sym (cong (T.connecting-pullback .fst) equal) ∙ connecting-suspended-zero y })
