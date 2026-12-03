{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalSlantPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cup
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Continuation.ReaderSphereCupFactor as Factor

module At (X : Pointed₀) (p q : ℕ) where
  private
    S = S₊∙ q
    D = p + q
  sphere-cross : coHomRed p ℤ/2 X → coHomRed D ℤ/2 (X ⋀∙ S)
  sphere-cross x = Cup.At.cross X S p q x (Gen.Top.generator q)
  read : coHomRed D ℤ/2 (X ⋀∙ S) → coHomRed p ℤ/2 X
  read = ST.map (Factor.At.From.coefficient p q X)
  abstract
    section : (x : coHomRed p ℤ/2 X) → read (sphere-cross x) ≡ x
    section = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (Factor.At.Pure.cancels p q X f)
    expansion : (u : coHomRed D ℤ/2 (X ⋀∙ S)) → u ≡ sphere-cross (read u)
    expansion = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (Factor.At.From.factors p q X f)
  injects : (x y : coHomRed p ℤ/2 X) → sphere-cross x ≡ sphere-cross y → x ≡ y
  injects x y e = sym (section x) ∙ cong read e ∙ section y
  module Along {Y : Pointed₀} (v : S →∙ Y) where
    inc = idfun∙ X ⋀→∙ v
    slant : coHomRed D ℤ/2 (X ⋀∙ Y) → coHomRed p ℤ/2 X
    slant z = read (coHomFun∙ D inc z)
    normalized : (z : coHomRed D ℤ/2 (X ⋀∙ Y)) → coHomFun∙ D inc z ≡ sphere-cross (slant z)
    normalized z = expansion (coHomFun∙ D inc z)

module Pullback {X X′ Y Y′ : Pointed₀} (f : X′ →∙ X) (g : Y′ →∙ Y) (p q : ℕ) (v : S₊∙ q →∙ Y′) where
  private
    module S = At X p q
    module T = At X′ p q
    module H = Exact.Functor ℤ/2 (p + q) using (compose)
    e : (f ⋀→∙ g) ∘∙ (idfun∙ X′ ⋀→∙ v) ≡ (idfun∙ X ⋀→∙ (g ∘∙ v)) ∘∙ (f ⋀→∙ idfun∙ _)
    e = sym (⋀→∙-comp (idfun∙ X′) f v g) ∙ cong₂ _⋀→∙_
      (∘∙-idˡ f ∙ sym (∘∙-idʳ f)) (sym (∘∙-idˡ (g ∘∙ v)))
      ∙ ⋀→∙-comp f (idfun∙ X) (idfun∙ _) (g ∘∙ v)
  abstract
    natural : (z : coHomRed (p + q) ℤ/2 (X ⋀∙ Y)) →
      T.Along.slant v (coHomFun∙ (p + q) (f ⋀→∙ g) z) ≡ coHomFun∙ p f (S.Along.slant (g ∘∙ v) z)
    natural z = T.injects _ _ (sym (T.Along.normalized v (coHomFun∙ (p + q) (f ⋀→∙ g) z))
      ∙ H.compose (idfun∙ X′ ⋀→∙ v) (f ⋀→∙ g) z ∙ cong (λ h → coHomFun∙ (p + q) h z) e
      ∙ sym (H.compose (f ⋀→∙ idfun∙ _) (idfun∙ X ⋀→∙ (g ∘∙ v)) z)
      ∙ cong (coHomFun∙ (p + q) (f ⋀→∙ idfun∙ _)) (S.Along.normalized (g ∘∙ v) z)
      ∙ Cup.Pullback.natural f (idfun∙ _) p q _ (Gen.Top.generator q)
      ∙ cong (Cup.At.cross X′ (S₊∙ q) p q _) (Exact.Functor.identity ℤ/2 q _ (Gen.Top.generator q)))
