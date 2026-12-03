{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CupSuspensionEquivalence where

-- The specified cup suspension is an actual untruncated mapping-space
-- equivalence.  Its set truncation is an equivalence on the library's
-- actual reduced cohomology types, and actual Sq commutes with it.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid; suspFun∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRed; coHomFun∙; subst-EM-0ₖ)
open import HopfInvariantOne.Geometry.CircleSuspensionStability
open import HopfInvariantOne.SteenrodSource.LinearCartanAll using (linear-output-degree)

open PlusBis

private
  variable
    ℓ ℓ' : Level

cup-suspension-iso : {A : Pointed ℓ} (n : ℕ)
  → Iso (A →∙ EM∙ ℤ/2 n) (Susp∙ (typ A) →∙ EM∙ ℤ/2 (suc n))
cup-suspension-iso n = compIso
  (pre∘∙equiv (cup-loop-pointed-equivalence n)) ΩSuspAdjointIso

cup-suspension-underlying : {A : Pointed ℓ} (n : ℕ)
  → Iso.fun (cup-suspension-iso {A = A} n) ≡ cup-suspend n
cup-suspension-underlying n = refl

cup-suspension-natural : {A : Pointed ℓ} {B : Pointed ℓ'}
  (n : ℕ) (f : A →∙ EM∙ ℤ/2 n) (g : B →∙ A)
  → cup-suspend n f ∘∙ suspFun∙ (g .fst) ≡ cup-suspend n (f ∘∙ g)
cup-suspension-natural n f g = ΣPathP
  ((funExt λ { north → refl ; south → refl ; (merid b i) → refl })
    , sym (rUnit refl))

cup-suspension-red : {A : Pointed ℓ} (n : ℕ)
  → coHomRed n ℤ/2 A → coHomRed (suc n) ℤ/2 (Susp∙ (typ A))
cup-suspension-red n = ST.map (cup-suspend n)

cup-suspension-red-equivalence : {A : Pointed ℓ} (n : ℕ)
  → coHomRed n ℤ/2 A ≃ coHomRed (suc n) ℤ/2 (Susp∙ (typ A))
cup-suspension-red-equivalence n = isoToEquiv (ST.setTruncIso (cup-suspension-iso n))

cup-suspension-red-natural : {A : Pointed ℓ} {B : Pointed ℓ'}
  (n : ℕ) (g : B →∙ A) (x : coHomRed n ℤ/2 A)
  → coHomFun∙ (suc n) (suspFun∙ (g .fst)) (cup-suspension-red n x)
    ≡ cup-suspension-red n (coHomFun∙ n g x)
cup-suspension-red-natural n g = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ f → cong ST.∣_∣₂ (cup-suspension-natural n f g))

SqRed : {A : Pointed ℓ} (n i : ℕ) → i ≤ n
  → coHomRed n ℤ/2 A → coHomRed (i +' n) ℤ/2 A
SqRed n i p = ST.map (Sq∙ n i p ∘∙_)

reduced-degree-map : {A : Pointed ℓ} {n m : ℕ} (p : n ≡ m)
  → coHomRed n ℤ/2 A → coHomRed m ℤ/2 A
reduced-degree-map p = ST.map ((subst (EM ℤ/2) p , subst-EM-0ₖ p) ∘∙_)

Sq-reduced-suspension-stability : {A : Pointed ℓ}
  (n i : ℕ) (p : i ≤ n) (q : i ≤ suc n) (x : coHomRed n ℤ/2 A)
  → SqRed (suc n) i q (cup-suspension-red n x)
    ≡ reduced-degree-map (linear-output-degree n i)
        (cup-suspension-red (i +' n) (SqRed n i p x))
Sq-reduced-suspension-stability n i p q = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ f → cong ST.∣_∣₂ (Sq-suspension-stability n i p q f))
