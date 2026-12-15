{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CoefficientShift where

-- Full faithfulness of looping on coefficient maps out of K(ℤ,r).
-- Restrict to the generating sphere before and after looping. The
-- resulting square commutes by the definition of the stability map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc)
open import Cubical.Data.Bool using (true; false)
open import Cubical.HITs.Sn using (S₊; S₊∙; IsoSucSphereSusp; IsoSucSphereSusp∙')
open import Cubical.HITs.Susp using (Susp∙; fromSusp→toΩ; ΩSuspAdjointIso; toSuspPointed)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
open import Cubical.Homotopy.Group.Base using (Ω→SphereMap; isEquiv-Ω→SphereMap₀)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.Properties using (Kn≃ΩKn+1; Kn≃ΩKn+1∙; Kn→ΩKn+10ₖ)

private
  K = coHomK-ptd

  restrict : (n : ℕ) (Y : Pointed₀) → isHomogeneous Y → isOfHLevel (3 + n) (typ Y) →
    Iso (K (suc n) →∙ Y) (S₊∙ (suc n) →∙ Y)
  Iso.fun (restrict n Y hom level) (f , p) = (λ x → f T.∣ x ∣ₕ) , p
  Iso.inv (restrict n Y hom level) (f , p) = T.rec level f , p
  Iso.sec (restrict n Y hom level) _ = refl
  Iso.ret (restrict n Y hom level) (f , p) = →∙Homogeneous≡ hom
    (funExt (T.elim (λ _ → isOfHLevelPath (3 + n) level _ _) (λ _ → refl)))

  loop : (n : ℕ) (Y : Pointed₀) → isHomogeneous Y → isOfHLevel (4 + n) (typ Y) →
    isEquiv (Ω→ {A = K (2 + n)} {B = Y})
  loop n Y hom level = lCancelIsEquiv (Iso.fun bottom) Ω→
    (subst isEquiv (funExt (λ f → →∙Homogeneous≡ (isHomogeneousPath _ _) refl))
      (isoToIsEquiv top)) (isoToIsEquiv bottom)
    where
    e : K (suc n) ≃∙ Ω (K (2 + n))
    e = Kn≃ΩKn+1 , Kn→ΩKn+10ₖ (suc n)
    top : Iso (K (2 + n) →∙ Y) (S₊∙ (suc n) →∙ Ω Y)
    top = compIso (restrict (suc n) Y hom level) (invIso ΩSuspAdjointIso)
    bottom : Iso (Ω (K (2 + n)) →∙ Ω Y) (S₊∙ (suc n) →∙ Ω Y)
    bottom = compIso (invIso (post∘∙equiv e))
      (restrict n (Ω Y) (isHomogeneousPath _ _) (level _ _))

  -- The case of the zero-sphere is just evaluation at its other point.
  points : (X : Pointed₀) → X ≃∙ (S₊∙ 0 →∙ X ∙)
  points X = (Ω→SphereMap 0 , isEquiv-Ω→SphereMap₀) , pf
    where
    pf : Ω→SphereMap 0 {A = X} (pt X) ≡ const∙ _ _
    fst (pf i) false = pt X
    fst (pf i) true = pt X
    snd (pf i) = refl

  zero-step : (X Y : Pointed₀) → isHomogeneous Y → isEquiv (post∘∙ (S₊∙ 0) {A = X} {B = Y})
  zero-step X Y hom = lCancelIsEquiv (Iso.inv (post∘∙equiv (points X))) (post∘∙ (S₊∙ 0))
    (subst isEquiv (funExt natural) (isoToIsEquiv (pre∘∙equiv (points Y))))
    (isoToIsEquiv (invIso (post∘∙equiv (points X))))
    where
    natural : (f : X →∙ Y) → ≃∙map (points Y) ∘∙ f ≡ post∘∙ (S₊∙ 0) f ∘∙ ≃∙map (points X)
    natural f = →∙Homogeneous≡ (isHomogeneous→∙ hom) (funExt λ x →
      →∙Homogeneous≡ hom (funExt λ { false → refl ; true → sym (snd f) }))

  adj : (P Z : Pointed₀) → (Susp∙ (typ P) →∙ Z ∙) ≃∙ (P →∙ Ω Z ∙)
  adj P Z = isoToEquiv (invIso ΩSuspAdjointIso) , →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ _ → snd (Ω→ (const∙ (Susp∙ (typ P)) Z)))

  suspend : (P X Y : Pointed₀)
    → isEquiv (Ω→ {A = X} {B = Y})
    → isEquiv (post∘∙ P {A = Ω X} {B = Ω Y})
    → isEquiv (post∘∙ (Susp∙ (typ P)) {A = X} {B = Y})
  suspend P X Y e r = lCancelIsEquiv (Iso.fun (pre∘∙equiv (adj P Y))) (post∘∙ (Susp∙ (typ P)))
    (subst isEquiv (funExt natural)
      (snd (compEquiv (compEquiv (Ω→ , e) (post∘∙ P , r))
        (isoToEquiv (invIso (post∘∙equiv (adj P X)))))))
    (isoToIsEquiv (pre∘∙equiv (adj P Y)))
    where
    natural : (f : X →∙ Y) →
      post∘∙ P (Ω→ f) ∘∙ ≃∙map (adj P X) ≡ ≃∙map (adj P Y) ∘∙ post∘∙ (Susp∙ (typ P)) f
    natural f = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _)) (funExt λ g →
      →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
        cong (λ z → fst z (fst (toSuspPointed P) x)) (sym (Ω→∘∙ f g))))

  post : (d k : ℕ) (X Y : Pointed₀) → X ≡ K (suc (d + k))
    → isHomogeneous Y → isOfHLevel (3 + (d + k)) (typ Y)
    → isEquiv (post∘∙ (S₊∙ d) {A = X} {B = Y})
  post zero k X Y eq hom level = zero-step X Y hom
  post (suc d) k X Y eq hom level = subst (λ P → isEquiv (post∘∙ P {A = X} {B = Y}))
    (sym (ua∙ (isoToEquiv (IsoSucSphereSusp d)) (IsoSucSphereSusp∙' d)))
    (suspend (S₊∙ d) X Y
      (subst (λ Z → isEquiv (Ω→ {A = Z} {B = Y})) (sym eq) (loop (d + k) Y hom level))
      (post d k (Ω X) (Ω Y) (cong Ω eq ∙ sym (Kn≃ΩKn+1∙ {n = suc (d + k)}))
        (isHomogeneousPath _ _) (level _ _)))

  abstract
    spheres : (d k : ℕ) (Y : Pointed₀)
      → isHomogeneous Y → isOfHLevel (2 + (d + suc k)) (typ Y)
      → isEquiv (post∘∙ (S₊∙ d) {A = K (d + suc k)} {B = Y})
    spheres d k Y hom level = post d k _ Y (cong K (+-suc d k)) hom
      (subst (λ n → isOfHLevel (2 + n) (typ Y)) (+-suc d k) level)

module On (d k : ℕ) (A : AbGroup ℓ-zero) where
  n = 2 + k
  m = d + n

  shift : (G : K n ≃∙ (S₊∙ d →∙ K m ∙)) →
    (K m →∙ EM∙ A m) → K n →∙ (S₊∙ d →∙ EM∙ A m ∙)
  shift G F = post∘∙ (S₊∙ d) F ∘∙ ≃∙map G

  abstract
    shifts : (G : K n ≃∙ (S₊∙ d →∙ K m ∙)) → isEquiv (shift G)
    shifts G = snd (compEquiv
      (post∘∙ (S₊∙ d) , spheres d (suc k) (EM∙ A m) (isHomogeneousEM {G = A} m) (hLevelEM A m))
      (isoToEquiv (invIso (post∘∙equiv G))))
