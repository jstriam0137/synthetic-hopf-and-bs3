{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CohomologySuspension where

-- The ordinary one-fold cohomology suspension in positive degrees,
-- computed on pointed representatives using the pinned EM delooping.
-- Its definition on reduced classes first pulls back along the counit
-- and then applies the inverse of the actual suspension equivalence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRed; coHom≅coHomRed)
open import HopfInvariantOne.Geometry.EMModTwoEndomorphisms using (K)
open import HopfInvariantOne.Geometry.CofiberCounit using (counit; adjoint-postcompose)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop∙)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (cup-suspension-iso)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (standard-loop-equivalence; cup-loop-standard)

module In (B : Pointed₀) (n : ℕ) where
  normalized : (B →∙ K (suc n)) → Ω B →∙ K n
  normalized g = ≃∙map (invEquiv∙ (standard-loop-equivalence n)) ∘∙ Ω→ g

  inverse-suspension : (B →∙ K (suc n)) → Ω B →∙ K n
  inverse-suspension g = Iso.inv (cup-suspension-iso n) (g ∘∙ counit B)

  abstract
    adjunct : ∀ g → cup-loop∙ n ∘∙ normalized g ≡ Ω→ g
    adjunct g = cong (_∘∙ normalized g) (cup-loop-standard n)
      ∙ →∙Homogeneous≡ (isHomogeneousPath _ _)
           (funExt (λ z → secEq (standard-loop-equivalence n .fst) (Ω→ g .fst z)))

    forward : ∀ g → Iso.fun (cup-suspension-iso n) (normalized g) ≡ g ∘∙ counit B
    forward g = cong (Iso.fun ΩSuspAdjointIso) (adjunct g ∙ sym (∘∙-idˡ (Ω→ g)))
      ∙ sym (adjoint-postcompose (idfun∙ (Ω B)) g)

    computes : ∀ g → inverse-suspension g ≡ normalized g
    computes g = cong (Iso.inv (cup-suspension-iso n)) (sym (forward g))
      ∙ Iso.ret (cup-suspension-iso n) (normalized g)

  reduce : coHom (suc n) ℤ/2 (typ B) ≃ coHomRed (suc n) ℤ/2 B
  reduce = coHom≅coHomRed n ℤ/2 B .fst

  σ : coHom (suc n) ℤ/2 (typ B) → coHom n ℤ/2 (typ (Ω B))
  σ y = ST.map (λ g → inverse-suspension g .fst) (reduce .fst y)

  abstract
    on-pointed : ∀ g → σ ST.∣ g .fst ∣₂ ≡ ST.∣ normalized g .fst ∣₂
    on-pointed g = cong (ST.map (λ h → inverse-suspension h .fst)) (secEq reduce ST.∣ g ∣₂)
      ∙ cong (λ h → ST.∣ h .fst ∣₂) (computes g)

private
  choose-under-truncation : ∀ {ℓ} {A : Type ℓ} (z : ST.∥ A ∥₂)
    → PT.∥ Σ[ a ∈ A ] ST.∣ a ∣₂ ≡ z ∥₁
  choose-under-truncation = ST.elim (λ _ → isProp→isSet PT.squash₁) (λ a → PT.∣ a , refl ∣₁)

pointed-representative : (B : Pointed₀) (n : ℕ) (y : coHom (suc n) ℤ/2 (typ B))
  → PT.∥ Σ[ g ∈ (B →∙ K (suc n)) ] ST.∣ g .fst ∣₂ ≡ y ∥₁
pointed-representative B n y = PT.map
  (λ { (g , p) → g , cong (invEq R) p ∙ retEq R y })
  (choose-under-truncation (R .fst y))
  where R = In.reduce B n
