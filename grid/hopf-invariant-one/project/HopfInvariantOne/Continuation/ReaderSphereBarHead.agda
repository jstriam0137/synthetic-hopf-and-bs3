{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderSphereBarHead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-zero; +-suc; inj-m+; injSuc; snotz)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; 0ₕ∙; substℕ-coHomRed)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
import HopfInvariantOne.Geometry.LoopedCofiberAugmentation as Aug
import HopfInvariantOne.Geometry.LoopedSphereFundamental as Sphere
import HopfInvariantOne.Geometry.SphereFundamentalCross as Top
import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial
import HopfInvariantOne.Geometry.BarSphereAugmentationGrade as Bar
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Continuation.ReaderSphereAugmentation as Orient

module At {A U : Pointed₀} (r n m : ℕ) (o : Sphere.Oriented r n m)
  (p : A →∙ S₊∙ (suc n)) (q : U →∙ S₊∙ (suc m)) (a : A →∙ (Ω^ r) U)
  (e : Ω^→ r q ∘∙ a ≡ Sphere.Oriented.sphere-map o ∘∙ p) where
  private
    X = S₊∙ (suc n)
    Y = S₊∙ (suc m)
    module C = Aug.At p q r a (Sphere.Oriented.sphere-map o) e
    module O = Orient.Oriented r n m o p q a e
    module Low = Top.Top (suc n)
    module High = Top.Top (suc m)
    H : ℕ → Pointed₀ → AbGroup ℓ-zero
    H d X = coHomRedGr d ℤ/2 X
  base : (d : ℕ) {j : ℕ} (h : j ≡ r + d) → AbGroupHom (H j Y) (H d X)
  base d h = compGroupHom (GroupEquiv→GroupHom (substℕ-coHomRed {A = Y} {G = ℤ/2} h)) (C.base-map d)
  private
    top : {B : AbGroup ℓ-zero} (lo : AbGroupEquiv B (H (suc n) X)) (hi : AbGroupEquiv B (H (suc m) Y))
      (h : suc m ≡ r + suc n) (x : B .fst) → base (suc n) h .fst (hi .fst .fst x) ≡ lo .fst .fst x
    top {B} lo hi h x = ℤ/2-elim {A = λ k → High.read u ≡ k → f .fst u ≡ v}
      (λ z → cong (f .fst) (is-zero z) ∙ IsGroupHom.pres1 (f .snd) ∙ sym (low-zero z))
      (λ z → cong (f .fst) (one z) ∙ O.generator h ∙ sym (Low.nonzero→generator v λ nv →
        High.nonzero (sym (one z) ∙ cong (hi .fst .fst)
          (isoFunInjective (equivToIso (lo .fst)) _ _ (nv ∙ sym (IsGroupHom.pres1 (lo .snd))))
          ∙ IsGroupHom.pres1 (hi .snd)))) (High.read u) refl
      where
      u = hi .fst .fst x
      v = lo .fst .fst x
      f = base (suc n) h
      is-zero : High.read u ≡ fzero → u ≡ 0ₕ∙ (suc m)
      is-zero z = isoFunInjective High.coordinate _ _ (z ∙ sym High.read-zero)
      one : High.read u ≡ fone → u ≡ High.generator
      one z = isoFunInjective High.coordinate _ _ (z ∙ sym High.read-one)
      low-zero : High.read u ≡ fzero → v ≡ 0ₕ∙ (suc n)
      low-zero z = cong (lo .fst .fst)
        (isoFunInjective (equivToIso (hi .fst)) _ _ (is-zero z ∙ sym (IsGroupHom.pres1 (hi .snd)))) ∙ IsGroupHom.pres1 (lo .snd)
    agree : {B : AbGroup ℓ-zero} {d j : ℕ} (dn : suc n ≡ d) (jm : suc m ≡ j)
      (lo : AbGroupEquiv B (H d X)) (hi : AbGroupEquiv B (H j Y)) (h : j ≡ r + d) (x : B .fst) →
      base d h .fst (hi .fst .fst x) ≡ lo .fst .fst x
    agree {B} dn jm = J (λ d _ → {j : ℕ} → suc m ≡ j → (lo : AbGroupEquiv B (H d X))
      (hi : AbGroupEquiv B (H j Y)) (h : j ≡ r + d) (x : B .fst) → base d h .fst (hi .fst .fst x) ≡ lo .fst .fst x)
      (J (λ j _ → (lo : AbGroupEquiv B (H (suc n) X)) (hi : AbGroupEquiv B (H j Y))
        (h : j ≡ r + suc n) (x : B .fst) → base (suc n) h .fst (hi .fst .fst x) ≡ lo .fst .fst x) top) dn jm

  module BarHead (range : G.Cutoffs) where
    private
      module D = Bar.At range n
      module U = Bar.At range m
      module B (t : ℕ) = G.In.At range 0 t using (Bar)
    abstract
      natural : (t : ℕ) (h : suc (m + t) ≡ r + suc (n + t)) (x : B.Bar t .fst) →
        base (suc (n + t)) h .fst (U.equivalence t .fst .fst x) ≡ D.equivalence t .fst .fst x
      natural zero = agree (sym (cong suc (+-zero n))) (sym (cong suc (+-zero m))) (D.equivalence 0) (U.equivalence 0)
      natural (suc t) h x = null _ ∙ sym (null _)
        where
        null : (y : D.target (suc t) .fst) → y ≡ 0ₕ∙ (suc (n + suc t))
        null = Initial.Initial.other-degree n (n + suc t) (λ p → snotz (inj-m+ {m = n} (injSuc p ∙ sym (+-zero n))))
