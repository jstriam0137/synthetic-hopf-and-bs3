{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereHomotopyFactorization where

-- Membership in the image of an actual π-map means precisely a
-- merely existing pointed factorization of the given sphere map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Group.Base using (π'Gr≅πGr; Ω^→≈post∘∙; IsoSphereMapΩ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)

module At {ℓ : Level} (n : ℕ) where
  A = S₊∙ (2 + n)
  model : (X : Pointed ℓ) → Iso ST.∥ A →∙ X ∥₂ (πAb n X .fst)
  model X = π'Gr≅πGr (suc n) X .fst
  cl : {X : Pointed ℓ} → (A →∙ X) → πAb n X .fst
  cl {X} u = Iso.fun (model X) ST.∣ u ∣₂

  representative : (X : Pointed ℓ) (x : πAb n X .fst) → PT.∥ Σ[ h ∈ (A →∙ X) ] cl h ≡ x ∥₁
  representative X x = PT.map (λ { (h , q) → h , (cong (Iso.fun (model X)) q ∙ Iso.sec (model X) x) })
    (choose (Iso.inv (model X) x))
    where
    choose : (z : ST.∥ A →∙ X ∥₂) → PT.∥ Σ[ h ∈ (A →∙ X) ] ST.∣ h ∣₂ ≡ z ∥₁
    choose = ST.elim (λ _ → isProp→isSet PT.squash₁) (λ h → PT.∣ h , refl ∣₁)

  natural : {X Y : Pointed ℓ} (v : X →∙ Y) (u : A →∙ X) → πAbMap n v .fst (cl u) ≡ cl (v ∘∙ u)
  natural {X} {Y} v u = isoFunInjective (invIso (model Y)) _ _
    (cong ST.∣_∣₂ (sym (funExt⁻ (cong fst (Ω^→≈post∘∙ (suc n) v)) _)
      ∙ cong (v ∘∙_) (Iso.ret (IsoSphereMapΩ (2 + n)) u)) ∙ sym (Iso.ret (model Y) _))

  factor : {X Y : Pointed ℓ} (v : X →∙ Y) (u : A →∙ Y) → isInIm (πAbMap n v) (cl u)
    → PT.∥ Σ[ h ∈ (A →∙ X) ] v ∘∙ h ≡ u ∥₁
  factor {X} {Y} v u = PT.rec PT.squash₁ λ { (x , vx) →
    PT.rec PT.squash₁ (λ { (h , hx) → PT.map (λ e → h , e) (Iso.fun ST.PathIdTrunc₀Iso
      (isoFunInjective (model Y) _ _ (sym (natural v h) ∙ cong (πAbMap n v .fst) hx ∙ vx))) }) (representative X x) }
