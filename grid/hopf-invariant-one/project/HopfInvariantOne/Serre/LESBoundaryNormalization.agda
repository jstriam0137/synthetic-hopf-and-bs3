{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.LESBoundaryNormalization where

-- Comparison of the pinned πLES boundary with the canonical adjacent-
-- degree boundary. The whole interchange sign is proved on loop
-- representatives; it disappears for an actual exponent-two fiber group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Path using (sym-cong-sym≡id)
open import Cubical.Data.Nat
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→; Ω→∘∙; flipΩPath; flipΩIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.Homotopy.Group.LES as LES
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap; module FiberLES)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as Shift
open import HopfInvariantOne.Serre.LESBoundaryInterchange using (inverse-loop; module Iterated)

private variable ℓ : Level

inverse-twice : (X : Pointed ℓ) → Ω→ (inverse-loop X) ∘∙ inverse-loop (Ω X) ≡ idfun∙ (Ω (Ω X))
inverse-twice X = →∙Homogeneous≡ (isHomogeneousPath _ _)
  (funExt λ p → sym (rUnit (cong sym (sym p))) ∙ sym (sym-cong-sym≡id p))

loop-preserves-inverse : {A B : Pointed ℓ} (h : A →∙ B) (p : typ (Ω A))
  → Ω→ h .fst (sym p) ≡ sym (Ω→ h .fst p)
loop-preserves-inverse {A = A} {B = B} = →∙J
  (λ b h → (p : typ (Ω A)) → Ω→ h .fst (sym p) ≡ sym (Ω→ h .fst p))
  (λ h p → sym (rUnit (cong h (sym p))) ∙ cong sym (rUnit (cong h p)))

module Construction {A B : Pointed ℓ} (f : A →∙ B) (hom : isHomogeneous (fiber∙ f)) where
  module I = Iterated f hom
  F = fiber∙ f
  canonical : (r : ℕ) → (Ω^ (suc r)) B →∙ (Ω^ r) F
  canonical zero = boundary f
  canonical (suc r) = Ω→ (canonical r)

  signed : (r : ℕ) → (I.pinned r ≡ canonical r)
    ⊎ (I.pinned r ≡ canonical r ∘∙ inverse-loop ((Ω^ r) B))
  signed zero = inl (∘∙-idʳ (boundary f))
  signed (suc r) with signed r
  ... | inl equal = inr (I.step r ∙ cong (λ h → Ω→ h ∘∙ inverse-loop ((Ω^ (suc r)) B)) equal)
  ... | inr equal = inl (I.step r
    ∙ cong (λ h → Ω→ h ∘∙ inverse-loop ((Ω^ (suc r)) B)) equal
    ∙ cong (_∘∙ inverse-loop ((Ω^ (suc r)) B)) (Ω→∘∙ (canonical r) (inverse-loop ((Ω^ r) B)))
    ∙ ∘∙-assoc (canonical (suc r)) (Ω→ (inverse-loop ((Ω^ r) B))) (inverse-loop ((Ω^ (suc r)) B))
    ∙ cong (canonical (suc r) ∘∙_) (inverse-twice ((Ω^ r) B))
    ∙ ∘∙-idˡ (canonical (suc r)))

  flatten : (r : ℕ) → PathP (λ i → flipΩPath {A = B} r i →∙ (Ω^ r) F)
    (canonical r) (Ω^→ r (boundary f))
  flatten zero = refl
  flatten (suc r) i = Ω→ (flatten r i)

  flattened : (r : ℕ) (p : typ ((Ω^ (suc r)) B))
    → canonical r .fst p ≡ Ω^→ r (boundary f) .fst (Iso.fun (flipΩIso {A = B} r) p)
  flattened r p i = flatten r i .fst (transport-filler (cong fst (flipΩPath {A = B} r)) p i)

  module At (n : ℕ) (self : (x : πAb n F .fst) → AbGroupStr.-_ (πAb n F .snd) x ≡ x) where
    r = 2 + n
    E = Shift.one n B

    representative : (p : typ ((Ω^ (suc r)) B)) → ST.∣ I.pinned r .fst p ∣₂ ≡ ST.∣ canonical r .fst p ∣₂
    representative p with signed r
    ... | inl equal = cong (λ h → ST.∣ h .fst p ∣₂) equal
    ... | inr equal = cong (λ h → ST.∣ h .fst p ∣₂) equal
      ∙ cong ST.∣_∣₂ (loop-preserves-inverse (canonical (suc n)) p)
      ∙ self ST.∣ canonical r .fst p ∣₂

    on-shifted : (z : πAb n (Ω B) .fst)
      → FiberLES.boundary f n .fst (E .fst .fst z) ≡ πAbMap n (boundary f) .fst z
    on-shifted = ST.elim (λ _ → ST.isSetPathImplicit) (λ a →
      representative (Iso.inv (flipΩIso {A = B} r) a)
      ∙ cong ST.∣_∣₂ (flattened r (Iso.inv (flipΩIso {A = B} r) a)
        ∙ cong (Ω^→ r (boundary f) .fst) (Iso.sec (flipΩIso {A = B} r) a)))

    actual-boundary : (x : πAb (suc n) B .fst)
      → FiberLES.boundary f n .fst x ≡ πAbMap n (boundary f) .fst (invEq (E .fst) x)
    actual-boundary x = sym (cong (FiberLES.boundary f n .fst) (secEq (E .fst) x))
      ∙ on-shifted (invEq (E .fst) x)
