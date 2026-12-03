{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.RelativeLoopShift where

-- The actual loop/fiber equivalences and actual relative homotopy-group
-- shifts.  Projection and boundary compatibility below refer to the
-- explicitly named pinned ΩLES constructions, so no orientation or
-- unidentified loop-boundary convention is silently substituted.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
  using (idGroupEquiv; compGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→)
open import Cubical.Homotopy.Group.Base using (πIso; GrIso-πΩ-π)
import Cubical.Homotopy.Group.LES as LES
open import HopfInvariantOne.Geometry.HomotopyLES

private
  variable
    ℓ : Level

loop-fiber-equivalence : {A B : Pointed ℓ} (r : ℕ) (f : A →∙ B)
  → (Ω^ r) (fiber∙ f) ≃∙ fiber∙ (Ω^→ r f)
loop-fiber-equivalence = LES.Ω^Fibre≃∙

fiber-loop-equivalence : {A B : Pointed ℓ} (r : ℕ) (f : A →∙ B)
  → fiber∙ (Ω^→ r f) ≃∙ (Ω^ r) (fiber∙ f)
fiber-loop-equivalence = LES.Ω^Fibre≃∙⁻

fiber-inclusion : {A B : Pointed ℓ} (f : A →∙ B) → fiber∙ f →∙ A
fiber-inclusion f = fst , refl

loop-fiber-projection : {A B : Pointed ℓ} (r : ℕ) (f : A →∙ B)
  → fiber-inclusion (Ω^→ r f) ∘∙ ≃∙map (loop-fiber-equivalence r f)
    ≡ Ω^→ r (fiber-inclusion f)
loop-fiber-projection = LES.Ω^fibf→A≡

-- This is the actual boundary in the iterated loop-space LES.  The
-- comparison with the boundary of Ω^r f is a full pointed equality.
loop-space-boundary : {A B : Pointed ℓ} (r : ℕ) (f : A →∙ B)
  → (Ω^ (suc r)) B →∙ (Ω^ r) (fiber∙ f)
loop-space-boundary r f = LES.ΩLES.ΩB→Ω^fibf f r

looped-arrow-boundary : {A B : Pointed ℓ} (r : ℕ) (f : A →∙ B)
  → (Ω^ (suc r)) B →∙ fiber∙ (Ω^→ r f)
looped-arrow-boundary r f = LES.ΩLES.ΩB→fibΩ^f f r

loop-fiber-boundary : {A B : Pointed ℓ} (r : ℕ) (f : A →∙ B)
  → ≃∙map (loop-fiber-equivalence r f) ∘∙ loop-space-boundary r f
    ≡ looped-arrow-boundary r f
loop-fiber-boundary r f =
  sym (∘∙-assoc (≃∙map (loop-fiber-equivalence r f))
    (≃∙map (fiber-loop-equivalence r f)) (looped-arrow-boundary r f))
  ∙ cong (_∘∙ looped-arrow-boundary r f) (LES.Ω^Fibre≃∙retr r f)
  ∙ ∘∙-idʳ (looped-arrow-boundary r f)

homotopy-loop-shift-one : (n : ℕ) (X : Pointed ℓ)
  → AbGroupEquiv (πAb n (Ω X)) (πAb (suc n) X)
homotopy-loop-shift-one n X = GroupIso→GroupEquiv (GrIso-πΩ-π {A = X} (suc n))

homotopy-loop-shift : (r n : ℕ) (X : Pointed ℓ)
  → AbGroupEquiv (πAb n ((Ω^ r) X)) (πAb (r + n) X)
homotopy-loop-shift zero n X = idGroupEquiv
homotopy-loop-shift (suc r) n X =
  subst (λ k → AbGroupEquiv (πAb n ((Ω^ (suc r)) X)) (πAb k X)) (+-suc r n)
    (compGroupEquiv (homotopy-loop-shift-one n ((Ω^ r) X))
      (homotopy-loop-shift r (suc n) X))

-- RelativeAb n f is π_(n+2)(fiber f), i.e. the relative homotopy group
-- π_(n+3)(B,A) in the usual convention for an arrow f:A→B.
RelativeAb : {A B : Pointed ℓ} (n : ℕ) (f : A →∙ B) → AbGroup ℓ
RelativeAb n f = πAb n (fiber∙ f)

relative-loop-shift : {A B : Pointed ℓ} (r n : ℕ) (f : A →∙ B)
  → AbGroupEquiv (RelativeAb n (Ω^→ r f)) (RelativeAb (r + n) f)
relative-loop-shift r n f = compGroupEquiv
  (πIso (fiber-loop-equivalence r f) (suc n))
  (homotopy-loop-shift r n (fiber∙ f))

relative-loop-shift-inverse : {A B : Pointed ℓ} (r n : ℕ) (f : A →∙ B)
  → (RelativeAb (r + n) f .fst) → (RelativeAb n (Ω^→ r f) .fst)
relative-loop-shift-inverse r n f = invEq (relative-loop-shift r n f .fst)
