{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereSmashProjectionNull where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SmashSphereFirstRestriction as Sphere
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

private K = EM∙ ℤ/2

Kills : {A B : Pointed₀} → (A →∙ B) → ℕ → Type₀
Kills {B = B} f d = (u : coHomRed d ℤ/2 B) → coHomFun∙ {G = ℤ/2} d f u ≡ 0ₕ∙ d

module Suspend {A B : Pointed₀} (f : A →∙ B) (d : ℕ) where
  private module S = LES.Suspension ℤ/2 d
  abstract
    kills : Kills f d → Kills (suspFun∙ (f .fst)) (suc d)
    kills kill u = cong (coHomFun∙ {G = ℤ/2} (suc d) (suspFun∙ (f .fst))) (sym (S.up-down u))
      ∙ S.up-natural f (S.down .fst u) ∙ cong (S.up .fst) (kill (S.down .fst u))
      ∙ IsGroupHom.pres1 (S.up {A = A} .snd)

module Restrict {A B : Pointed₀} (f : A →∙ B) (q d : ℕ) (kill : Kills f d) where
  private
    S = S₊∙ q
    D = K (q + d)
    Nulls : Pointed₀ → Type₀
    Nulls T = (u : B →∙ T) → PT.∥ u ∘∙ f ≡ const∙ A T ∥₁
    at-EM : Nulls (K d)
    at-EM u = Iso.fun ST.PathIdTrunc₀Iso (kill ST.∣ u ∣₂)
    curried-nulls : Nulls (S →∙ D ∙)
    curried-nulls = subst Nulls (Sphere.target-chart q d) at-EM

  abstract
    sphere : (u : B ⋀∙ S →∙ D) → PT.∥ u ∘∙ (f ⋀→∙ idfun∙ S) ≡ const∙ (A ⋀∙ S) D ∥₁
    sphere u = PT.map (λ null → cong (_∘∙ (f ⋀→∙ idfun∙ S)) (sym (Iso.sec (Smash.adjunctionIso B S D) u))
      ∙ Smash.uncurry-precompose {A = A} {A' = B} {B = S} {C = D} f (Iso.inv (Smash.adjunctionIso B S D) u)
      ∙ cong (Smash.uncurry {A = A} {B = S} {C = D}) null ∙ Smash.uncurry-constant A S D)
      (curried-nulls (Iso.inv (Smash.adjunctionIso B S D) u))

    along : {Z : Pointed₀} (s : S →∙ Z) (u : B ⋀∙ Z →∙ D) →
      PT.∥ u ∘∙ (f ⋀→∙ s) ≡ const∙ (A ⋀∙ S) D ∥₁
    along s u = PT.map (λ null → cong (u ∘∙_) factor
      ∙ sym (∘∙-assoc u (idfun∙ B ⋀→∙ s) (f ⋀→∙ idfun∙ S)) ∙ null)
      (sphere (u ∘∙ (idfun∙ B ⋀→∙ s)))
      where
      factor : (f ⋀→∙ s) ≡ (idfun∙ B ⋀→∙ s) ∘∙ (f ⋀→∙ idfun∙ S)
      factor = cong₂ _⋀→∙_ (sym (∘∙-idʳ f)) (sym (∘∙-idˡ s)) ∙ ⋀→∙-comp f (idfun∙ B) (idfun∙ S) s

