{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ReducedDegreeTransportPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substEquiv)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import HopfInvariantOne.Geometry.ReducedExternalCupLinearity as Change

module At (p q : ℕ) (e : p ≡ q) where
  cast : (X : Pointed₀) → coHomRed p ℤ/2 X → coHomRed q ℤ/2 X
  cast X = Change.Transport.hom X p q e .fst
  abstract
    faithful-zero : (X : Pointed₀) (x : coHomRed p ℤ/2 X) → cast X x ≡ 0ₕ∙ q → x ≡ 0ₕ∙ p
    faithful-zero X x eq = isoFunInjective (equivToIso (substEquiv (λ n → coHomRed n ℤ/2 X) e)) _ _
      (eq ∙ sym (IsGroupHom.pres1 (Change.Transport.hom X p q e .snd)))
    natural : {X Y : Pointed₀} (f : X →∙ Y) (x : coHomRed p ℤ/2 Y)
      → coHomFun∙ q f (cast Y x) ≡ cast X (coHomFun∙ p f x)
    natural {X} {Y} f x = J (λ n s → coHomFun∙ n f (subst (λ d → coHomRed d ℤ/2 Y) s x)
      ≡ subst (λ d → coHomRed d ℤ/2 X) s (coHomFun∙ p f x))
      (cong (coHomFun∙ p f) (transportRefl x) ∙ sym (transportRefl (coHomFun∙ p f x))) e
