{-# OPTIONS --safe --cubical --guardedness #-}
module OddProduct where

-- For a curried map V → S² → K(A,n), evaluation at the basepoint
-- gives the degree-n part. After a mere nullhomotopy of this part,
-- the remaining based family lives in degree n-2.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base using (IsoSphereMapΩ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; ΩEM+1→EM-refl)

private
  module Sphere (A : AbGroup ℓ-zero) where
    based = λ (n : ℕ) → S₊∙ 2 →∙ EM∙ A n

    twice : (n : ℕ) → based (suc (suc n)) ≡ EM A n
    twice n = isoToPath (IsoSphereMapΩ {A = EM∙ A (suc (suc n))} 2)
      ∙ cong (λ X → typ (Ω X)) (ua∙ (isoToEquiv (invIso (Iso-EM-ΩEM+1 {G = A} (suc n))))
        (ΩEM+1→EM-refl {G = A} (suc n)))
      ∙ isoToPath (invIso (Iso-EM-ΩEM+1 {G = A} n))

    first : isContr (based 1)
    first = subst isContr (sym (isoToPath (IsoSphereMapΩ {A = EM∙ A 1} 2)))
      (refl , hLevelEM A 1 _ _ _ _ refl)

  families : {Y : Type₀} (V : Type₀) → isContr Y → isContr S.∥ (V → Y) ∥₂
  families V (y , h) = S.∣ (λ _ → y) ∣₂ , S.elim (λ _ → S.isSetPathImplicit)
    (λ f → cong S.∣_∣₂ (funExt λ v → h (f v)))

module _ (V : Type₀) (A : AbGroup ℓ-zero) where
  private
    split : (n : ℕ) → isContr S.∥ (V → EM A n) ∥₂
      → isContr S.∥ (V → Sphere.based A n) ∥₂
      → isContr S.∥ (V → S₊ 2 → EM A n) ∥₂
    split n ev b = S.∣ z ∣₂ , S.elim (λ _ → S.isSetPathImplicit) null
      where
      Y = EM∙ A n
      z : V → S₊ 2 → typ Y
      z _ _ = pt Y
      forget : (V → S₊∙ 2 →∙ Y) → V → S₊ 2 → typ Y
      forget g v = fst (g v)
      null : (f : V → S₊ 2 → typ Y) → S.∣ z ∣₂ ≡ S.∣ f ∣₂
      null f = T.rec (S.squash₂ _ _) (λ p → cong (S.map forget)
        (isContr→isProp b S.∣ (λ _ → const∙ _ Y) ∣₂
          S.∣ (λ v → f v , funExt⁻ p v) ∣₂))
        (Iso.fun S.PathIdTrunc₀Iso
          (isContr→isProp ev S.∣ (λ v → f v (ptSn 2)) ∣₂ S.∣ (λ _ → pt Y) ∣₂))

  degree-one : isContr S.∥ (V → EM A 1) ∥₂ → isContr S.∥ (V → S₊ 2 → EM A 1) ∥₂
  degree-one c = split 1 c (families V (Sphere.first A))

  degree : (n : ℕ) → isContr S.∥ (V → EM A (suc (suc n))) ∥₂
    → isContr S.∥ (V → EM A n) ∥₂
    → isContr S.∥ (V → S₊ 2 → EM A (suc (suc n))) ∥₂
  degree n high low = split (suc (suc n)) high
    (subst (λ Y → isContr S.∥ (V → Y) ∥₂) (sym (Sphere.twice A n)) low)

  product : ((k : ℕ) → isContr S.∥ (V → EM A (suc (k · 2))) ∥₂)
    → (k : ℕ) → isContr S.∥ (V → S₊ 2 → EM A (suc (k · 2))) ∥₂
  product odd zero = degree-one (odd zero)
  product odd (suc k) = degree (suc (k · 2)) (odd (suc k)) (odd k)
