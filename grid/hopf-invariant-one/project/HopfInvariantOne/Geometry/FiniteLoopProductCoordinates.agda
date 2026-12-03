{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteLoopProductCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath; isHomogeneous)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.FinData.Base as F
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→const)
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
open import HopfInvariantOne.Geometry.IteratedCoefficientSquare using (lift-map; lift-map-comp)
open import HopfInvariantOne.Geometry.IteratedCoefficientEquivalence using (lift-equiv)
open import HopfInvariantOne.Geometry.FiniteExternalCupComparison using (module Product; axis; put)

module Coordinates {n : ℕ} (X : F.Fin n → Pointed₀) where
  LX : F.Fin n → Pointed₀
  LX = λ i → Ω (X i)
  distribute : Ω (Product.P X) ≃∙ Product.P LX
  distribute .fst = isoToEquiv exchange
    where
    exchange : Iso (typ (Ω (Product.P X))) (typ (Product.P LX))
    Iso.fun exchange p i j = p j i
    Iso.inv exchange h j i = h i j
    Iso.sec exchange h = refl
    Iso.ret exchange h = refl
  distribute .snd = refl
  evaluate : (i : F.Fin n) → Product.projection LX i ∘∙ ≃∙map distribute ≡ Ω→ (Product.projection X i)
  evaluate i = →∙Homogeneous≡ (isHomogeneousPath _ refl) (funExt λ q →
    doubleCompPath-filler refl (λ j → q j i) refl)

read : {n : ℕ} (X : F.Fin n → Pointed₀) (k : ℕ) → typ (Loops k (Product.P X)) → (i : F.Fin n) → typ (Loops k (X i))
read X k h i = lift-map k (Product.projection X i) .fst h

coordinates : {n : ℕ} (X : F.Fin n → Pointed₀) (k : ℕ) → isEquiv (read X k)
coordinates X zero = idEquiv _ .snd
coordinates {n} X (suc k) = subst isEquiv (funExt λ h → funExt λ i →
  cong (λ g → g .fst h) (sym (lift-map-comp k (Product.projection LX i) (≃∙map e))
    ∙ cong (lift-map k) (Coordinates.evaluate X i)))
  (compEquiv (lift-map k (≃∙map e) .fst , lift-equiv k (≃∙map e) (e .fst .snd))
    (read LX k , coordinates LX k) .snd)
  where
  LX : F.Fin n → Pointed₀
  LX = λ i → Ω (X i)
  e : Ω (Product.P X) ≃∙ Product.P LX
  e = Coordinates.distribute X

private
  same : {n : ℕ} (X : F.Fin n → Pointed₀) (i : F.Fin n) (a : typ (X i)) → put X i a i ≡ a
  same X F.zero a = refl
  same X (F.suc i) a = same (λ j → X (F.suc j)) i a
  other : {n : ℕ} (X : F.Fin n → Pointed₀) (i j : F.Fin n) (a : typ (X i)) →
    (i ≡ j → ⊥) → put X i a j ≡ pt (X j)
  other X F.zero F.zero a neq = Cubical.Data.Empty.rec (neq refl)
  other X F.zero (F.suc j) a neq = refl
  other X (F.suc i) F.zero a neq = refl
  other X (F.suc i) (F.suc j) a neq = other (λ l → X (F.suc l)) i j a (λ p → neq (cong F.suc p))
  id-loop : (A : Pointed₀) → Ω→ (idfun∙ A) ≡ idfun∙ (Ω A)
  id-loop A = →∙Homogeneous≡ (isHomogeneousPath _ refl) (funExt λ h → sym (doubleCompPath-filler refl h refl))
  lift-id : (k : ℕ) (A : Pointed₀) → lift-map k (idfun∙ A) ≡ idfun∙ (Loops k A)
  lift-id zero A = refl
  lift-id (suc k) A = cong (lift-map k) (id-loop A) ∙ lift-id k (Ω A)
  lift-const : (k : ℕ) (A B : Pointed₀) → lift-map k (const∙ A B) ≡ const∙ (Loops k A) (Loops k B)
  lift-const zero A B = refl
  lift-const (suc k) A B = cong (lift-map k) (Ω→const {A = A} {B = B}) ∙ lift-const k (Ω A) (Ω B)

module H {n : ℕ} (X : F.Fin n → Pointed₀) (hom : (i : F.Fin n) → isHomogeneous (X i)) where
  on : (k : ℕ) (i : F.Fin n) (a : typ (Loops k (X i))) →
    read X k (lift-map k (axis X i) .fst a) i ≡ a
  on k i a = cong (λ g → g .fst a) (sym (lift-map-comp k (Product.projection X i) (axis X i))
    ∙ cong (lift-map k) (→∙Homogeneous≡ (hom i) (funExt (same X i))) ∙ lift-id k (X i))
  off : (k : ℕ) (i j : F.Fin n) (neq : i ≡ j → ⊥) (a : typ (Loops k (X i))) →
    read X k (lift-map k (axis X i) .fst a) j ≡ pt (Loops k (X j))
  off k i j neq a = cong (λ g → g .fst a) (sym (lift-map-comp k (Product.projection X j) (axis X i))
    ∙ cong (lift-map k) (→∙Homogeneous≡ (hom j) (funExt λ x → other X i j x neq))
    ∙ lift-const k (X i) (X j))
