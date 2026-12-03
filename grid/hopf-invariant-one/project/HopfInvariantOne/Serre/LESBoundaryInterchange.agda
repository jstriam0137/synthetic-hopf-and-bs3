{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.LESBoundaryInterchange where

-- The actual pinned normalized loop-LES boundary interchanges one loop
-- coordinate with the fiber-null coordinate. This is one inversion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path using (flipSquare; sym≡flipSquare; flipSquare≡cong-sym)
open import Cubical.Data.Nat
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→; Ω→∘)
import Cubical.Homotopy.Group.LES as LES
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)

private variable ℓ : Level
inverse-loop : (X : Pointed ℓ) → Ω X →∙ Ω X
inverse-loop X = sym , refl

module Strict {A : Pointed ℓ} {B : Type ℓ} (f : typ A → B) where
  Z : Pointed ℓ
  Z = B , f (pt A)
  q : A →∙ Z
  q = f , refl
  strict-boundary : Ω Z →∙ fiber∙ q
  strict-boundary = (λ p → pt A , p) , refl

  normalized : isHomogeneous (fiber∙ q) → boundary q ≡ strict-boundary
  normalized h = →∙Homogeneous≡ h (funExt λ p i → pt A , lUnit p (~ i))

  inverse-value : (p : typ (Ω (Ω Z)))
    → Iso.inv (LES.ΩFibreIso q) (boundary (Ω→ q) .fst p)
      ≡ (λ i → pt A , flipSquare p i)
  inverse-value p j i = pt A , LES.←∙∙lCancel-refl-refl p j i

  one-value : isHomogeneous (fiber∙ q) → (p : typ (Ω (Ω Z)))
    → Iso.inv (LES.ΩFibreIso q) (boundary (Ω→ q) .fst p)
      ≡ Ω→ (boundary q) .fst (sym p)
  one-value hom p = inverse-value p
    ∙ (λ j i → pt A , sym≡flipSquare p (~ j) i)
    ∙ rUnit (cong (strict-boundary .fst) (sym p))
    ∙ cong (λ a → Ω→ a .fst (sym p)) (sym (normalized hom))

one-value : {A B : Pointed ℓ} (f : A →∙ B) → isHomogeneous (fiber∙ f)
  → (p : typ (Ω (Ω B))) → Iso.inv (LES.ΩFibreIso f) (boundary (Ω→ f) .fst p)
    ≡ Ω→ (boundary f) .fst (sym p)
one-value {A = A} {B = B} = →∙J
  (λ b f → isHomogeneous (fiber∙ f) → (p : typ (Ω (Ω (typ B , b))))
    → Iso.inv (LES.ΩFibreIso f) (boundary (Ω→ f) .fst p)
      ≡ Ω→ (boundary f) .fst (sym p))
  (λ f → Strict.one-value {A = A} f)

module Iterated {A B : Pointed ℓ} (f : A →∙ B) (hom : isHomogeneous (fiber∙ f)) where
  pinned = LES.ΩLES.ΩB→Ω^fibf f
  homogeneous : (r : ℕ) → isHomogeneous (fiber∙ (Ω^→ r f))
  homogeneous zero = hom
  homogeneous (suc r) = LES.isHomogeneousΩ^→fib r f

  step : (r : ℕ) → pinned (suc r)
    ≡ Ω→ (pinned r) ∘∙ inverse-loop ((Ω^ (suc r)) B)
  step r = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ p →
    cong (Ω→ (≃∙map (LES.Ω^Fibre≃∙⁻ r f)) .fst) (one-value (Ω^→ r f) (homogeneous r) p)
    ∙ sym (Ω→∘ (≃∙map (LES.Ω^Fibre≃∙⁻ r f)) (boundary (Ω^→ r f)) (sym p)))
