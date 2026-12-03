{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalAxisSlantScalar where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (subst⁻; substSubst⁻)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Smash
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.SphereExternalCoefficient as Product
import HopfInvariantOne.Continuation.SphericalAxisCycle as Test
import HopfInvariantOne.Continuation.SphericalAxisCoefficient as Coeff
import HopfInvariantOne.Continuation.SphericalCupSlantRead as Read
import HopfInvariantOne.Continuation.SphericalSlantPullback as Slant

private
  F : Pointed₀ → ℕ → Type₀
  F Z n = Full.Forms.G Z n .fst
  H : Pointed₀ → ℕ → Type₀
  H Z n = coHomRed n ℤ/2 Z
  reindex : (Z : Pointed₀) {n m : ℕ} (a : n ≡ m) (t : F Z n) (z : H Z m) →
    t .fst .fst (subst⁻ (H Z) a z) ≡ (subst (F Z) a t) .fst .fst z
  reindex Z {n} a t = J (λ m a → (z : H Z m) → t .fst .fst (subst⁻ (H Z) a z) ≡ (subst (F Z) a t) .fst .fst z)
    (λ z → cong (t .fst .fst) (substRefl {B = H Z} {x = n} z)
      ∙ cong (λ (s : F Z n) → s .fst .fst z) (sym (substRefl {B = F Z} {x = n} t))) a

module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (i j : ℕ) where
  private
    p = 3 + i
    q = 3 + j
    S = S₊∙ p
    Q = PointedArrow.Cofiber g
    Z = PointedArrow.Cofiber (idfun∙ S ⋀→∙ g)
    module C′ = Smash.Right S g
  module Along (y : S₊∙ (suc q) →∙ Q) (d : ℕ) (e : p + q ≡ d) (e′ : p + suc q ≡ suc d) where
    private
      module V = Test.At.Along f g i j y d e e′
      module U = Coeff.At.Along g (suc i) (suc q) y
      module Read′ = Read.At Q Z (suc i) (suc q) C′.equivalence y (Product.At.orientation p (suc q))
      module Sl = Slant.At.Along S p (suc q) y
    abstract
      scalar : (z : H Z (suc d)) → Gen.Top.read p (Sl.slant (coHomFun∙ (p + suc q) C′.backward (subst⁻ (H Z) e′ z)))
        ≡ V.form .fst .fst z
      scalar z = sym (Read′.scalar (subst⁻ (H Z) e′ z)) ∙ reindex Z e′ U.form z
