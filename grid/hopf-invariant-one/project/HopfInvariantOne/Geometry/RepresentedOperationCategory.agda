{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RepresentedOperationCategory where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.UniversalProjectiveWordReadback as U
import HopfInvariantOne.Geometry.RepresentedCohomologyOperations as Ops

K : ℕ → Type₀
K n = EM ℤ/2 n
Hom : ℕ → ℕ → Type₀
Hom n m = coHom m ℤ/2 (K n)
unit : (n : ℕ) → Hom n n
unit n = ST.∣ (λ x → x) ∣₂
compose : ∀ {n m t} → Hom m t → Hom n m → Hom n t
compose {n} {m} {t} g f = U.At.Test.pull (K n) m f t .fst g

left : ∀ {n m} (f : Hom n m) → compose (unit m) f ≡ f
left {n} {m} = ST.elim (λ _ → ST.isSetPathImplicit) λ f → refl
right : ∀ {n m} (f : Hom n m) → compose f (unit n) ≡ f
right {n} {m} = ST.elim (λ _ → ST.isSetPathImplicit) λ f → refl
assoc : ∀ {n m t s} (h : Hom t s) (g : Hom m t) (f : Hom n m) →
  compose h (compose g f) ≡ compose (compose h g) f
assoc {n} {m} {t} {s} = ST.elim3 (λ _ _ _ → ST.isSetPathImplicit) (λ h g f → refl)
natural : ∀ {n m t} (f : Hom n m) (g : Hom m t) (X : Type₀) (c : coHom n ℤ/2 X) →
  Ops.At.realize n t (compose g f) .fst X c ≡ Ops.At.realize m t g .fst X (Ops.At.realize n m f .fst X c)
natural {n} {m} {t} f g X c = ST.elim3
  {D = λ f g c → Ops.At.realize n t (compose g f) .fst X c ≡ Ops.At.realize m t g .fst X (Ops.At.realize n m f .fst X c)}
  (λ _ _ _ → ST.isSetPathImplicit) (λ h k u → refl) f g c
