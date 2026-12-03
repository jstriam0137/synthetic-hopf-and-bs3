{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.FiberEquivalences where

-- Equivalences of actual fibers use the same maps as the checked
-- pointed-arrow-square functor, so its projection/boundary naturality
-- applies without replacing the fiber map by an unrelated equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma
open import HopfInvariantOne.Geometry.RawArrowSquareNaturality
  using (pointed-transport; pointed-transport-refl)
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber

transport-is-equivalence : {ℓ : Level} {A B : Pointed ℓ} (p : A ≡ B)
  → isEquiv (pointed-transport p .fst)
transport-is-equivalence {A = A} = J
  (λ B p → isEquiv (pointed-transport p .fst))
  (subst (λ f → isEquiv (f .fst)) (sym (pointed-transport-refl A)) (idEquiv (typ A) .snd))

transport-equivalence : {ℓ : Level} {A B : Pointed ℓ} (p : A ≡ B) → A ≃∙ B
transport-equivalence p =
  (pointed-transport p .fst , transport-is-equivalence p) , pointed-transport p .snd

post-is-equivalence : {ℓ : Level} {A B C : Pointed ℓ}
  (f : A →∙ B) (e : B ≃∙ C)
  → isEquiv (Fiber.post-fiber f (≃∙map e) .fst)
post-is-equivalence {A = A} {C = C} f e = Equiv∙J
  (λ B e → (f : A →∙ B) → isEquiv (Fiber.post-fiber f (≃∙map e) .fst))
  (λ f → subst isEquiv
    (sym (funExt λ (x , p) → ΣPathP (refl , sym (rUnit p))))
    (idEquiv (typ (fiber∙ f)) .snd)) e f

post-equivalence : {ℓ : Level} {A B C : Pointed ℓ}
  (f : A →∙ B) (e : B ≃∙ C) → fiber∙ f ≃∙ fiber∙ (≃∙map e ∘∙ f)
post-equivalence f e =
  (Fiber.post-fiber f (≃∙map e) .fst , post-is-equivalence f e) ,
  Fiber.post-fiber f (≃∙map e) .snd

pre-is-equivalence : {ℓ : Level} {A B C : Pointed ℓ}
  (g : B →∙ C) (e : A ≃∙ B)
  → isEquiv (Fiber.pre-fiber g (≃∙map e) .fst)
pre-is-equivalence {B = B} {C = C} g e = Equiv∙J
  (λ A e → (g : B →∙ C) → isEquiv (Fiber.pre-fiber g (≃∙map e) .fst))
  (λ g → idEquiv (typ (fiber∙ g)) .snd) e g

pre-equivalence : {ℓ : Level} {A B C : Pointed ℓ}
  (g : B →∙ C) (e : A ≃∙ B) → fiber∙ (g ∘∙ ≃∙map e) ≃∙ fiber∙ g
pre-equivalence g e =
  (Fiber.pre-fiber g (≃∙map e) .fst , pre-is-equivalence g e) ,
  Fiber.pre-fiber g (≃∙map e) .snd

arrow-path-equivalence : {ℓ : Level} {A B : Pointed ℓ}
  (f g : A →∙ B) (p : f ≡ g) → fiber∙ f ≃∙ fiber∙ g
arrow-path-equivalence f g p = transport-equivalence (cong fiber∙ p)

inverse-projection : {ℓ : Level} {X Y Z : Pointed ℓ}
  (e : X ≃∙ Y) (p : Y →∙ Z) (q : X →∙ Z)
  → p ∘∙ ≃∙map e ≡ q → q ∘∙ ≃∙map (invEquiv∙ e) ≡ p
inverse-projection e p q square =
  cong (_∘∙ ≃∙map (invEquiv∙ e)) (sym square)
  ∙ ∘∙-assoc p (≃∙map e) (≃∙map (invEquiv∙ e))
  ∙ cong (p ∘∙_) (≃∙→ret/sec∙ e .snd)
  ∙ ∘∙-idˡ p
