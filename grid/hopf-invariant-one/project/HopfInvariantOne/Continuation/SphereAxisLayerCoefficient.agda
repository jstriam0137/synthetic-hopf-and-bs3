{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphereAxisLayerCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice; substComposite)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; isSetℕ)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_; _⋀∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⊗_)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomRed; coHomFun∙; coHomHom∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Smash
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.ReducedExternalCupLinearity as Cup
import HopfInvariantOne.Geometry.ExternalCupCofiberQuotient as Quot
import HopfInvariantOne.Geometry.ExternalCupRightLayerDifferential as Diff

module At (S : Pointed₀) (p : ℕ) (u : coHomRed p ℤ/2 S) where
  private
    axis : {A B : Pointed₀} → (A →∙ B) → (S ⋀∙ A →∙ S ⋀∙ B)
    axis f = idfun∙ S ⋀→∙ f
    C = PointedArrow.Cofiber
    K : Pointed₀ → ℕ → Type₀
    K A d = coHomRed d ℤ/2 A
  module AtLayer {A B : Pointed₀} (f : A →∙ B) (q : ℕ) where
    private forward = Smash.Right.forward S f
    coefficient : AbGroupHom (coHomRedGr q ℤ/2 (C f)) (coHomRedGr (p + q) ℤ/2 (C (axis f)))
    coefficient = compGroupHom (Cup.At.right-hom S (C f) p q u) (coHomHom∙ (p + q) forward)
    in-degree : (d : ℕ) → p + q ≡ d → AbGroupHom (coHomRedGr q ℤ/2 (C f)) (coHomRedGr d ℤ/2 (C (axis f)))
    in-degree d e = compGroupHom coefficient (Cup.Transport.hom (C (axis f)) (p + q) d e)
    quotient : (v : K (C f) q) → coHomFun∙ (p + q) (PointedArrow.quotient (axis f)) (coefficient .fst v) ≡
      Cup.At.cross S B p q u (coHomFun∙ q (PointedArrow.quotient f) v)
    quotient = Quot.Right.formula S f p q u

module Pair (S : Pointed₀) {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (i j : ℕ) where
  private
    p = 3 + i
    q = 3 + j
    module T = Diff.At S f g i j
    module D = Geo.Differential f g ℤ/2 q
    module F (d : ℕ) = Geo.Differential (idfun∙ S ⋀→∙ f) (idfun∙ S ⋀→∙ g) ℤ/2 d
    Z = PointedArrow.Cofiber (idfun∙ S ⋀→∙ g)
    Z′ = S ⋀∙ PointedArrow.Cofiber g
    K : Pointed₀ → ℕ → Type₀
    K X d = coHomRed d ℤ/2 X
    forward = Smash.Right.forward S g
  module With (u : K S p) where
    private
      module V = At.AtLayer S p u f q
      module U = At.AtLayer S p u g (suc q)
      c = +-suc p q
    square : (v : K (PointedArrow.Cofiber f) q) →
      F.differential (p + q) .fst (V.coefficient .fst v) ≡
      subst (K Z) c (U.coefficient .fst (D.differential .fst v))
    square v = T.square (_⊗_ {AGr = coHomRedGr p ℤ/2 S} {BGr = coHomRedGr q ℤ/2 (PointedArrow.Cofiber f)} u v)
      ∙ sym (substCommSlice (K Z′) (K Z) (λ d → coHomFun∙ d forward) c _)
    in-degree : (d : ℕ) (e : p + q ≡ d) (e′ : p + suc q ≡ suc d) (v : K (PointedArrow.Cofiber f) q) →
      F.differential d .fst (V.in-degree d e .fst v) ≡ U.in-degree (suc d) e′ .fst (D.differential .fst v)
    in-degree d e e′ v = sym (substCommSlice (K (PointedArrow.Cofiber (idfun∙ S ⋀→∙ f))) (λ d → K Z (suc d))
      (λ d → F.differential d .fst) e (V.coefficient .fst v))
      ∙ cong (subst (K Z) (cong suc e)) (square v)
      ∙ sym (substComposite (K Z) c (cong suc e) _) ∙ cong (λ h → subst (K Z) h _) (isSetℕ _ _ _ e′)
