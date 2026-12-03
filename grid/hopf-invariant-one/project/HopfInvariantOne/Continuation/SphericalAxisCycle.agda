{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalAxisCycle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (subst⁻; substSubst⁻)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Continuation.SphereAxisLayerCoefficient as Axis
import HopfInvariantOne.Continuation.SphericalAxisCoefficient as Sphere

private
  F : Pointed₀ → ℕ → Type₀
  F X n = Full.Forms.G X n .fst
  H : Pointed₀ → ℕ → Type₀
  H X n = coHomRed n ℤ/2 X
  cast-read : (X : Pointed₀) {n m : ℕ} (e : n ≡ m) (t : F X n) (u : H X n) →
    (subst (F X) e t) .fst .fst (subst (H X) e u) ≡ t .fst .fst u
  cast-read X {n} e t u = J (λ m e → (subst (F X) e t) .fst .fst (subst (H X) e u) ≡ t .fst .fst u)
    (λ i → (substRefl {B = F X} {x = n} t i) .fst .fst (substRefl {B = H X} {x = n} u i)) e

module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (i j : ℕ) where
  private
    p = 3 + i
    q = 3 + j
    S = S₊∙ p
    u = Gen.Top.generator p
    Z = PointedArrow.Cofiber (idfun∙ S ⋀→∙ g)
    Z′ = PointedArrow.Cofiber (idfun∙ S ⋀→∙ f)
    module P = Axis.Pair.With S f g i j u
    module Low = Sphere.At f (suc i) q
    module High = Sphere.At g (suc i) (suc q)
    module L = Axis.At.AtLayer S p u f q
    module K = Axis.At.AtLayer S p u g (suc q)
    module D = Geo.Differential f g ℤ/2 q
    module Δ (d : ℕ) = Geo.Differential (idfun∙ S ⋀→∙ f) (idfun∙ S ⋀→∙ g) ℤ/2 d
    module T = Gen.Top (suc q)
  module Along (y : S₊∙ (suc q) →∙ PointedArrow.Cofiber g)
    (d : ℕ) (e : p + q ≡ d) (e′ : p + suc q ≡ suc d) where
    private module U = High.Along y
    form : F Z (suc d)
    form = subst (F Z) e′ U.form
    abstract
      reads : (v : H (PointedArrow.Cofiber g) (suc q)) → form .fst .fst (K.in-degree (suc d) e′ .fst v) ≡ T.read (coHomFun∙ (suc q) y v)
      reads v = cast-read Z e′ U.form (K.coefficient .fst v) ∙ U.computes v
      incoming : ((a : H (PointedArrow.Cofiber f) q) → T.read (coHomFun∙ (suc q) y (D.differential .fst a)) ≡ fzero) →
        (b : H Z′ d) → form .fst .fst (Δ.differential d .fst b) ≡ fzero
      incoming cycle b = cong (λ x → form .fst .fst (Δ.differential d .fst x)) decompose
        ∙ cong (form .fst .fst) (P.in-degree d e e′ a) ∙ reads (D.differential .fst a) ∙ cycle a
        where
        b′ : H Z′ (p + q)
        b′ = subst⁻ (H Z′) e b
        a : H (PointedArrow.Cofiber f) q
        a = Low.decode b′
        decompose : b ≡ L.in-degree d e .fst a
        decompose = sym (substSubst⁻ (H Z′) e b) ∙ cong (subst (H Z′) e) (Low.expand b′)
