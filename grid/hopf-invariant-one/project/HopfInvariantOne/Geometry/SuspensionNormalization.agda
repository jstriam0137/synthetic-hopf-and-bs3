{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SuspensionNormalization where

-- Over F₂ the previously specified cup suspension is the pinned
-- additive EM suspension.  Consequently the actual cofiber connecting
-- homomorphism commutes with the actual squares in the stable range.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Int using (pos)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (isHomogeneousEM; EM≃ΩEM+1; EM→ΩEM+1∙; EM→ΩEM+1-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRed; coHomRedGr; coHomFun∙; subst-EM-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod
  using (module coHomRedℤ)
open import HopfInvariantOne.Geometry.EMModTwoRigidity
open import HopfInvariantOne.Geometry.CircleSuspensionStability
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence
open import HopfInvariantOne.Geometry.ReducedSquareNaturality
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
open import HopfInvariantOne.SteenrodSource.LinearCartanAll using (linear-output-degree)

open PlusBis

private
  variable
    ℓ ℓ' : Level

standard-loop-equivalence : (n : ℕ)
  → EM∙ ℤ/2 n ≃∙ Ω (EM∙ ℤ/2 (suc n))
standard-loop-equivalence n = EM≃ΩEM+1 n , EM→ΩEM+1-0ₖ n

cup-loop-standard : (n : ℕ) → cup-loop∙ n ≡ EM→ΩEM+1∙ n
cup-loop-standard n = →∙Homogeneous≡ (isHomogeneousPath _ _)
  (funExt (EM-mod2-equivalences-pointwise n
    (cup-loop-pointed-equivalence n) (standard-loop-equivalence n)))

cup-suspend-standard : {A : Pointed ℓ} (n : ℕ) (f : A →∙ EM∙ ℤ/2 n)
  → cup-suspend n f ≡ coHomRedℤ.toSusp-coHomRed {G = ℤ/2} n f
cup-suspend-standard n f =
  cong (Iso.fun ΩSuspAdjointIso) (cong (_∘∙ f) (cup-loop-standard n))
  ∙ →∙Homogeneous≡ (isHomogeneousEM (suc n))
    (funExt λ { north → refl ; south → refl ; (merid a i) → refl })

standard-suspension : {A : Pointed ℓ} (n : ℕ)
  → AbGroupHom (coHomRedGr n ℤ/2 A) (coHomRedGr (suc n) ℤ/2 (Susp∙ (typ A)))
standard-suspension n = GroupIso→GroupHom
  (invGroupIso (coHomRedℤ.suspMapIso {G = ℤ/2} (pos n)))

cup-suspension-standard : {A : Pointed ℓ} (n : ℕ) (x : coHomRed n ℤ/2 A)
  → cup-suspension-red n x ≡ standard-suspension n .fst x
cup-suspension-standard n = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ f → cong ST.∣_∣₂ (cup-suspend-standard n f))

Sq-standard-suspension : {A : Pointed ℓ}
  (n i : ℕ) (p : i ≤ n) (q : i ≤ suc n) (x : coHomRed n ℤ/2 A)
  → SqRed (suc n) i q (standard-suspension n .fst x)
    ≡ reduced-degree-map (linear-output-degree n i)
      (standard-suspension (i +' n) .fst (SqRed n i p x))
Sq-standard-suspension n i p q x =
  cong (SqRed (suc n) i q) (sym (cup-suspension-standard n x))
  ∙ Sq-reduced-suspension-stability n i p q x
  ∙ cong (reduced-degree-map (linear-output-degree n i))
    (cup-suspension-standard (i +' n) (SqRed n i p x))

reduced-degree-map-natural : {A : Pointed ℓ} {B : Pointed ℓ'}
  {n m : ℕ} (p : n ≡ m) (f : A →∙ B) (x : coHomRed n ℤ/2 B)
  → coHomFun∙ m f (reduced-degree-map p x)
    ≡ reduced-degree-map p (coHomFun∙ n f x)
reduced-degree-map-natural p f = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ h → cong ST.∣_∣₂
    (∘∙-assoc (subst (EM ℤ/2) p , subst-EM-0ₖ p) h f))

module Connecting {A B : Pointed₀} (f : A →∙ B) where
  module C (d : ℕ) = LES.Sequence f ℤ/2 d

  Sq-connecting : (d i : ℕ) (p : i ≤ d) (q : i ≤ suc d)
    (x : coHomRed d ℤ/2 A)
    → SqRed (suc d) i q (C.connecting d .fst x)
      ≡ reduced-degree-map (linear-output-degree d i)
        (C.connecting (i +' d) .fst (SqRed d i p x))
  Sq-connecting d i p q x =
    sym (SqRed-natural (suc d) i q (connecting∙ (f .fst))
      (standard-suspension d .fst x))
    ∙ cong (coHomFun∙ (i +' suc d) (connecting∙ (f .fst)))
      (Sq-standard-suspension d i p q x)
    ∙ reduced-degree-map-natural (linear-output-degree d i)
      (connecting∙ (f .fst)) (standard-suspension (i +' d) .fst (SqRed d i p x))
