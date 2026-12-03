{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereExternalCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.Sn.Multiplication using (⋀S∙; isEquiv-⋀S)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Ring using (RingStr; module RingTheory)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import HopfInvariantOne.Geometry.SphereFundamentalCross as Lines
import HopfInvariantOne.Geometry.ExternalSquareProduct as Product
import HopfInvariantOne.Geometry.ColoredJoinSphereShift as Equivalence
import HopfInvariantOne.Geometry.CofiberCohomologyExact as LES
private module R = RingStr (ℤ/2Ring .snd)

cases : (n : ℕ) (P : coHomRed n ℤ/2 (Lines.Top.S n) → Type₀)
  → P (0ₕ∙ n) → P (Lines.Top.generator n) → (x : coHomRed n ℤ/2 (Lines.Top.S n)) → P x
cases n P z g x = subst P (Iso.ret T.coordinate x)
  (ℤ/2-elim {A = λ b → P (Iso.inv T.coordinate b)} (subst P (sym (Iso.ret T.coordinate _) ∙ cong (Iso.inv T.coordinate) T.read-zero) z)
    (subst P (sym (Iso.ret T.coordinate _) ∙ cong (Iso.inv T.coordinate) T.read-one) g) (T.read x))
  where module T = Lines.Top n

module At (p q : ℕ) where
  open Lines.At p q using (module P; module Q; module T; cross; fundamental-nonzero; zero-left; zero-right)
  M = P.S ⋀∙ Q.S
  orientation : T.S ≃∙ M
  orientation = invEquiv∙ ((⋀S∙ p q .fst , isEquiv-⋀S p q) , ⋀S∙ p q .snd)
  module Oriented (o : T.S ≃∙ M) where
    private pull = Equivalence.pull ℤ/2 (p + q) o
    read : coHomRed (p + q) ℤ/2 M → Fin 2
    read x = T.read (pull .fst .fst x)

    abstract
      on-fundamental : pull .fst .fst (cross P.generator Q.generator) ≡ T.generator
      on-fundamental = T.nonzero→generator _ λ z → fundamental-nonzero
        (isoFunInjective (equivToIso (pull .fst)) _ _ (z ∙ sym (IsGroupHom.pres1 (pull .snd))))

      product : (a : coHomRed p ℤ/2 P.S) (b : coHomRed q ℤ/2 Q.S)
        → read (cross a b) ≡ P.read a R.· Q.read b
      product = cases p (λ a → ∀ b → read (cross a b) ≡ P.read a R.· Q.read b)
        (λ b → cong read (zero-left b) ∙ read-zero ∙ sym (RingTheory.0LeftAnnihilates ℤ/2Ring (Q.read b))
          ∙ cong (R._· Q.read b) (sym P.read-zero))
        (cases q (λ b → read (cross P.generator b) ≡ P.read P.generator R.· Q.read b)
          (cong read (zero-right P.generator) ∙ read-zero ∙ sym (RingTheory.0RightAnnihilates ℤ/2Ring (P.read P.generator))
            ∙ cong (P.read P.generator R.·_) (sym Q.read-zero))
          (cong T.read on-fundamental ∙ T.read-one ∙ sym (R.·IdL fone)
            ∙ cong₂ R._·_ (sym P.read-one) (sym Q.read-one)))
        where
        read-zero : read (0ₕ∙ (p + q)) ≡ fzero
        read-zero = cong T.read (IsGroupHom.pres1 (pull .snd)) ∙ T.read-zero

      on-representatives : {A B : Pointed₀} (f : P.S →∙ A) (g : Q.S →∙ B)
        (u : coHomRed p ℤ/2 A) (v : coHomRed q ℤ/2 B)
        → T.read (coHomFun∙ (p + q) ((f ⋀→∙ g) ∘∙ ≃∙map o) (Product.At.cross A B p q u v))
        ≡ P.read (coHomFun∙ p f u) R.· Q.read (coHomFun∙ q g v)
      on-representatives f g u v = cong T.read (sym (LES.Functor.compose ℤ/2 (p + q) (≃∙map o) (f ⋀→∙ g) _))
        ∙ cong read (Product.Pullback.natural f g p q u v) ∙ product _ _
