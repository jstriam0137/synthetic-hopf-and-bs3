{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereTwistDetection where

-- Suspension detects the homotopy class of a positive-dimensional
-- sphere endomorphism by the pinned degree theorem. We apply this to
-- a domain given by a *specified* pointed equivalence to that sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Sn.Degree using (degree; degreeSusp; degree∥₂Iso)
open import Cubical.Homotopy.Group.PinSn using (πₙSⁿ-unpointIso)
open import Cubical.HITs.Susp.Base using (suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
import Cubical.HITs.SetTruncation as ST

sphere-suspension-detects : (n : ℕ) (f g : S₊∙ (suc n) →∙ S₊∙ (suc n))
  → suspFun∙ (f .fst) ≡ suspFun∙ (g .fst)
  → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂
sphere-suspension-detects n f g H = isoFunInjective (πₙSⁿ-unpointIso n) _ _
  (isoFunInjective (degree∥₂Iso n) (ST.∣ f .fst ∣₂) (ST.∣ g .fst ∣₂)
    (degreeSusp (suc n) (f .fst) ∙ cong (degree (2 + n)) (cong fst H)
      ∙ sym (degreeSusp (suc n) (g .fst))))

module Equivalent (n : ℕ) (X : Pointed₀) (e : X ≃∙ S₊∙ (suc n)) where
  S = S₊∙ (suc n)
  forward = ≃∙map e
  back = ≃∙map (invEquiv∙ e)

  cancel : (f : X →∙ S) → (f ∘∙ back) ∘∙ forward ≡ f
  cancel f = ∘∙-assoc f back forward ∙ cong (f ∘∙_) (≃∙→ret/sec∙ e .fst) ∙ ∘∙-idˡ f

  before : (v : X →∙ S) → suspFun∙ ((v ∘∙ back) .fst) ≡ suspFun∙ (v .fst) ∘∙ suspFun∙ (back .fst)
  before v = ΣPathP (suspFunComp (v .fst) (back .fst) , rUnit refl)

  detects : (f g : X →∙ S) → suspFun∙ (f .fst) ≡ suspFun∙ (g .fst)
    → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂
  detects f g H = cong ST.∣_∣₂ (sym (cancel f))
    ∙ cong (ST.map (_∘∙ forward)) (sphere-suspension-detects n (f ∘∙ back) (g ∘∙ back)
       (before f ∙ cong (_∘∙ suspFun∙ (back .fst)) H ∙ sym (before g)))
    ∙ cong ST.∣_∣₂ (cancel g)
