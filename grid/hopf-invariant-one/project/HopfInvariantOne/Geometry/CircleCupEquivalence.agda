{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CircleCupEquivalence where

-- The actual left cup product with the actual circle generator induces
-- the Eilenberg--Mac Lane suspension-loop equivalence.  The cup product
-- here is exactly the source Sq construction's CupArithmetic.mul.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Path
open import Cubical.Data.Nat
open import Cubical.Algebra.CommRing using (CommRing→Ring)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (subst-EM-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (gen-HⁿSⁿ-raw)
import Cubical.Cohomology.EilenbergMacLane.Gysin as Gysin
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.Geometry.EMCircleDetection
  using (S¹∙; circle-precomposition-detects-EM-maps)

open PlusBis

circle-generator : S¹∙ →∙ EM∙ ℤ/2 1
circle-generator = gen-HⁿSⁿ-raw (CommRing→Ring ℤ/2CommRing) 1

cup-circle : (n : ℕ) → EM ℤ/2 n → S¹∙ →∙ EM∙ ℤ/2 (suc n)
cup-circle n a .fst s = mul 1 n (circle-generator .fst s) a
cup-circle n a .snd = mul-zero-left 1 n a

cup-circle-zero : (n : ℕ)
  → cup-circle n (0ₖ n) ≡ const∙ S¹∙ (EM∙ ℤ/2 (suc n))
cup-circle-zero n = →∙Homogeneous≡ (isHomogeneousEM (suc n))
  (funExt λ s → mul-zero-right 1 n (circle-generator .fst s))

private
  module CupEq = Gysin.⌣Eq ℤ/2CommRing

  degree-equivalence : (n : ℕ) → EM∙ ℤ/2 (1 +' n) ≃∙ EM∙ ℤ/2 (suc n)
  degree-equivalence n = substEquiv (EM ℤ/2) (+'≡+ 1 n)
    , subst-EM-0ₖ (+'≡+ 1 n)

  library-circle-equivalence : (n : ℕ)
    → EM ℤ/2 n ≃ (S¹∙ →∙ EM∙ ℤ/2 (suc n))
  library-circle-equivalence n = compEquiv
    (CupEq.g-comm 1 n , CupEq.isEquivBiImpl 1 n .snd (CupEq.g-cute-equiv n 1))
    (isoToEquiv (pre∘∙equiv (degree-equivalence n)))

  cup-circle-library : (n : ℕ)
    → cup-circle n ≡ library-circle-equivalence n .fst
  cup-circle-library n = funExt λ a →
    →∙Homogeneous≡ (isHomogeneousEM (suc n))
      (funExt λ s → mul-source 1 n (circle-generator .fst s) a)

cup-circle-isEquiv : (n : ℕ) → isEquiv (cup-circle n)
cup-circle-isEquiv n = subst isEquiv (sym (cup-circle-library n))
  (library-circle-equivalence n .snd)

cup-circle-equivalence : (n : ℕ)
  → EM ℤ/2 n ≃ (S¹∙ →∙ EM∙ ℤ/2 (suc n))
cup-circle-equivalence n = cup-circle n , cup-circle-isEquiv n

cup-circle-pointed-equivalence : (n : ℕ)
  → EM∙ ℤ/2 n ≃∙ (S¹∙ →∙ EM∙ ℤ/2 (suc n) ∙)
cup-circle-pointed-equivalence n = cup-circle-equivalence n , cup-circle-zero n

cup-circle-detects-EM-maps : (n : ℕ)
  (f g : EM∙ ℤ/2 (2 + n) →∙ EM∙ ℤ/2 (2 + n))
  → ((a : EM ℤ/2 (suc n))
      → f ∘∙ cup-circle (suc n) a ≡ g ∘∙ cup-circle (suc n) a)
  → f ≡ g
cup-circle-detects-EM-maps n f g agrees =
  circle-precomposition-detects-EM-maps ℤ/2 ℤ/2 n f g λ h →
    subst (λ k → f ∘∙ k ≡ g ∘∙ k)
      (secEq (cup-circle-equivalence (suc n)) h)
      (agrees (invEq (cup-circle-equivalence (suc n)) h))

cup-circle-detects-EM-functions : (n : ℕ)
  (f g : EM∙ ℤ/2 (2 + n) →∙ EM∙ ℤ/2 (2 + n))
  → ((a : EM ℤ/2 (suc n)) (s : S¹)
      → f .fst (mul 1 (suc n) (circle-generator .fst s) a)
        ≡ g .fst (mul 1 (suc n) (circle-generator .fst s) a))
  → f ≡ g
cup-circle-detects-EM-functions n f g agrees =
  cup-circle-detects-EM-maps n f g λ a →
    →∙Homogeneous≡ (isHomogeneousEM (2 + n)) (funExt (agrees a))

-- The square of the circle generator is coherently null as an actual
-- function S¹ → EM₂.  This uses only the two zero laws of cup product,
-- not a cohomology class equality or a chosen truncated nullhomotopy.
private
  congruence-of-null-map : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'}
    (F : A → B) (z : B) (H : (a : A) → F a ≡ z)
    {a : A} (α : a ≡ a) → cong F α ≡ refl
  congruence-of-null-map F z H α =
    subst (λ K → cong K α ≡ refl) (sym (funExt H)) refl

  diagonal-loop-null : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'}
    (M : A → A → B) (a : A) (z : B)
    (right : (x : A) → M x a ≡ z)
    (left : (x : A) → M a x ≡ z)
    (α : a ≡ a) → cong (λ x → M x x) α ≡ refl
  diagonal-loop-null M a z right left α = cong₂Funct M α α
    ∙ cong₂ _∙_
        (congruence-of-null-map (λ x → M x a) z right α)
        (congruence-of-null-map (M a) z left α)
    ∙ sym (rUnit refl)

  circle-null-from-loop : ∀ {ℓ} {B : Type ℓ} (F : S¹ → B) (z : B)
    (h : F base ≡ z) → cong F loop ≡ refl → (s : S¹) → F s ≡ z
  circle-null-from-loop F z h p base = h
  circle-null-from-loop F z h p (loop i) j =
    compPath→Square (cong (_∙ h) p ∙ sym (lUnit h) ∙ rUnit h) i j

circle-generator-square-zero : (s : S¹)
  → mul 1 1 (circle-generator .fst s) (circle-generator .fst s) ≡ 0ₖ 2
circle-generator-square-zero = circle-null-from-loop
  (λ s → mul 1 1 (circle-generator .fst s) (circle-generator .fst s))
  (0ₖ 2) (mul-zero-left 1 1 (0ₖ 1))
  (λ i j → diagonal-loop-null (mul 1 1) (0ₖ 1) (0ₖ 2)
    (mul-zero-right 1 1) (mul-zero-left 1 1)
    (cong (circle-generator .fst) loop) i j)
