{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteProductHomotopy where

-- Actual abelian homotopy groups commute with finite dependent products.
-- The equivalence is proved to have the literal coordinate projection
-- homomorphisms as its components.  Only proved finite choice is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω≃∙; Ω→∘∙)
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)
import Cubical.HITs.SetTruncation as ST
import Cubical.Axiom.Choice as Finite
open import HopfInvariantOne.Geometry.HomotopyLES

private
  variable
    ℓ : Level

Product : {count : ℕ} → (Fin count → Pointed ℓ) → Pointed ℓ
Product X = ((j : _) → typ (X j)) , (λ j → pt (X j))

projection : {count : ℕ} (X : Fin count → Pointed ℓ) (j : Fin count)
  → Product X →∙ X j
projection X j = (λ x → x j) , refl

loop-product : {count : ℕ} (X : Fin count → Pointed ℓ)
  → Ω (Product X) ≃∙ Product (λ j → Ω (X j))
loop-product X = isoToEquiv (iso
  (λ p j i → p i j) (λ p i j → p j i)
  (λ _ → refl) (λ _ → refl)) , refl

loop-product-coordinate : {count : ℕ} (X : Fin count → Pointed ℓ) (j : Fin count)
  → projection (λ k → Ω (X k)) j ∘∙ ≃∙map (loop-product X)
    ≡ Ω→ (projection X j)
loop-product-coordinate X j = →∙Homogeneous≡ (isHomogeneousPath _ _)
  (funExt λ p → rUnit (λ i → p i j))

loops-product : {count : ℕ} (X : Fin count → Pointed ℓ) (q : ℕ)
  → (Ω^ q) (Product X) ≃∙ Product (λ j → (Ω^ q) (X j))
loops-product X zero = idEquiv∙ (Product X)
loops-product X (suc q) = compEquiv∙ (Ω≃∙ (loops-product X q))
  (loop-product (λ j → (Ω^ q) (X j)))

loops-product-coordinate : {count : ℕ} (X : Fin count → Pointed ℓ) (q : ℕ) (j : Fin count)
  → projection (λ k → (Ω^ q) (X k)) j ∘∙ ≃∙map (loops-product X q)
    ≡ Ω^→ q (projection X j)
loops-product-coordinate X zero j = ∘∙-idˡ (projection X j)
loops-product-coordinate X (suc q) j =
  sym (∘∙-assoc (projection (λ k → (Ω^ (suc q)) (X k)) j)
    (≃∙map (loop-product (λ k → (Ω^ q) (X k))))
    (Ω→ (≃∙map (loops-product X q))))
  ∙ cong (_∘∙ Ω→ (≃∙map (loops-product X q)))
    (loop-product-coordinate (λ k → (Ω^ q) (X k)) j)
  ∙ sym (Ω→∘∙ (projection (λ k → (Ω^ q) (X k)) j) (≃∙map (loops-product X q)))
  ∙ cong Ω→ (loops-product-coordinate X q j)

finite-set-trunc-product : {count : ℕ} (A : Fin count → Type ℓ)
  → ST.∥ ((j : Fin count) → A j) ∥₂ ≃ ((j : Fin count) → ST.∥ A j ∥₂)
finite-set-trunc-product {count = count} A = compEquiv (isoToEquiv setTruncTrunc2Iso)
  (compEquiv (_ , Finite.FinSatAC 2 count A)
    (equivΠCod λ _ → isoToEquiv (invIso setTruncTrunc2Iso)))

module Homotopy {count : ℕ} (X : Fin count → Pointed ℓ) (n : ℕ) where

  coordinate-hom : AbGroupHom (πAb n (Product X)) (ΠAbGroup (λ j → πAb n (X j)))
  coordinate-hom .fst x j = πAbMap n (projection X j) .fst x
  coordinate-hom .snd = makeIsGroupHom λ x y → funExt λ j →
    IsGroupHom.pres· (πAbMap n (projection X j) .snd) x y

  private
    raw-equivalence : πAb n (Product X) .fst ≃ ((j : Fin count) → πAb n (X j) .fst)
    raw-equivalence = compEquiv (isoToEquiv (ST.setTruncIso
      (equivToIso (loops-product X (2 + n) .fst))))
      (finite-set-trunc-product (λ j → typ ((Ω^ (2 + n)) (X j))))

    raw-computation : raw-equivalence .fst ≡ coordinate-hom .fst
    raw-computation = funExt (ST.elim
      (λ _ → isOfHLevelPath 2 (isSetΠ (λ _ → ST.isSetSetTrunc)) _ _)
      (λ p → funExt λ j → cong ST.∣_∣₂
        (cong (λ h → h .fst p) (loops-product-coordinate X (2 + n) j))))

  equivalence : AbGroupEquiv (πAb n (Product X)) (ΠAbGroup (λ j → πAb n (X j)))
  equivalence .fst = coordinate-hom .fst , subst isEquiv raw-computation (raw-equivalence .snd)
  equivalence .snd = coordinate-hom .snd

  coordinate-computation : (x : πAb n (Product X) .fst) (j : Fin count)
    → equivalence .fst .fst x j ≡ πAbMap n (projection X j) .fst x
  coordinate-computation x j = refl
