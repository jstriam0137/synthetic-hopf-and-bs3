{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SuspendedSqWitness where

-- A nonzero square on a reduced cofiber survives suspending its actual
-- attaching map. The zero computations are explicit for the chosen
-- cup-by-circle suspension and for the degree alignment.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (Sq∙; cup-loop∙)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence
open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (adjoint-constant)
import HopfInvariantOne.Geometry.SuspensionCofiber as SC

open PlusBis

Witness : (A : Pointed₀) (n i : ℕ) (p : i ≤ n) → Type₀
Witness A n i p = Σ[ x ∈ coHomRed n ℤ/2 A ] ¬ (SqRed n i p x ≡ 0ₕ∙ (i +' n))

degree-iso : (A : Pointed₀) {n m : ℕ} (p : n ≡ m) → Iso (coHomRed n ℤ/2 A) (coHomRed m ℤ/2 A)
degree-iso A p = ST.setTruncIso (pre∘∙equiv (pathToEquiv (cong (EM ℤ/2) p) , subst-EM-0ₖ p))

degree-zero : (A : Pointed₀) {n m : ℕ} (p : n ≡ m)
  → reduced-degree-map {A = A} p (0ₕ∙ n) ≡ 0ₕ∙ m
degree-zero A p = cong ST.∣_∣₂ (post∘∙ A (subst (EM ℤ/2) p , subst-EM-0ₖ p) .snd)

suspension-zero : (A : Pointed₀) (n : ℕ) → cup-suspension-red {A = A} n (0ₕ∙ n) ≡ 0ₕ∙ (suc n)
suspension-zero A n = cong ST.∣_∣₂
  (cong (Iso.fun ΩSuspAdjointIso) (post∘∙ A (cup-loop∙ n) .snd) ∙ adjoint-constant A (EM∙ ℤ/2 (suc n)))

suspended : (A : Pointed₀) (n i : ℕ) (p : i ≤ n) (q : i ≤ suc n)
  → Witness A n i p → Witness (Susp∙ (typ A)) (suc n) i q
suspended A n i p q (x , nonzero) = cup-suspension-red n x , λ fails → nonzero
  (isoFunInjective (ST.setTruncIso (cup-suspension-iso {A = A} (i +' n))) _ (0ₕ∙ _)
    (isoFunInjective (degree-iso (Susp∙ (typ A)) _) _ (0ₕ∙ _)
       (sym (Sq-reduced-suspension-stability n i p q x) ∙ fails ∙ sym (degree-zero _ _))
      ∙ sym (suspension-zero A (i +' n))))

SqRed-natural : {A B : Pointed₀} (g : A →∙ B) (n i : ℕ) (p : i ≤ n) (x : coHomRed n ℤ/2 B)
  → SqRed n i p (coHomFun∙ n g x) ≡ coHomFun∙ (i +' n) g (SqRed n i p x)
SqRed-natural g n i p = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ u → cong ST.∣_∣₂ (sym (∘∙-assoc (Sq∙ n i p) u g)))

pull : {A B : Pointed₀} (e : A ≃∙ B) (n i : ℕ) (p : i ≤ n) → Witness B n i p → Witness A n i p
pull {A} {B} e n i p (x , nz) = coHomFun∙ n (≃∙map e) x , λ fails → nz
  (isoFunInjective (ST.setTruncIso (invIso (post∘∙equiv e))) (SqRed n i p x) (0ₕ∙ _)
    (sym (SqRed-natural (≃∙map e) n i p x) ∙ fails ∙ sym (IsGroupHom.pres1 (coHomHom∙ (i +' n) (≃∙map e) .snd))))

suspend-attachment : {A B : Type₀} (f : A → B) (n i : ℕ) (p : i ≤ n) (q : i ≤ suc n)
  → Witness (cofib∙ f) n i p → Witness (cofib∙ (suspFun f)) (suc n) i q
suspend-attachment f n i p q w = pull (SC.Construction.equivalence f) (suc n) i q (suspended _ n i p q w)
