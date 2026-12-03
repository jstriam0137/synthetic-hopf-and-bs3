{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CircleSuspensionStability where

-- Actual Sq stability for the loop equivalence specified by left cup
-- with the circle generator.  All degree changes and pointed paths are
-- displayed; the linear Cartan identity is proved in SteenrodSource.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (subst-EM-0ₖ)
open import HopfInvariantOne.Geometry.EMCircleDetection
open import HopfInvariantOne.Geometry.CircleCupEquivalence
open import HopfInvariantOne.SteenrodSource.BasicLaws
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.LinearCartanAll
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base using (Sq)

open PlusBis

private
  variable
    ℓ ℓ' ℓ'' : Level

circle-loop-iso : {A : Pointed ℓ} → Iso (S¹∙ →∙ A) (typ (Ω A))
Iso.fun circle-loop-iso = circle-loop
Iso.inv circle-loop-iso = loop-as-circle
Iso.sec circle-loop-iso α = sym (rUnit α)
Iso.ret circle-loop-iso h = ΣPathP
  ((funExt λ { base → sym (h .snd)
             ; (loop i) j → doubleCompPath-filler
                 (sym (h .snd)) (cong (h .fst) loop) (h .snd) (~ j) i })
    , λ i j → h .snd (~ i ∨ j))

circle-loop-natural : {A : Pointed ℓ} {B : Pointed ℓ'}
  (f : A →∙ B) (h : S¹∙ →∙ A)
  → circle-loop (f ∘∙ h) ≡ Ω→ f .fst (circle-loop h)
circle-loop-natural f h = Ω→∘ f h loop

cup-loop : (n : ℕ) → EM ℤ/2 n → typ (Ω (EM∙ ℤ/2 (suc n)))
cup-loop n a = circle-loop (cup-circle n a)

cup-loop-zero : (n : ℕ) → cup-loop n (0ₖ n) ≡ refl
cup-loop-zero n = cong circle-loop (cup-circle-zero n) ∙ ∙∙lCancel refl

cup-loop∙ : (n : ℕ) → EM∙ ℤ/2 n →∙ Ω (EM∙ ℤ/2 (suc n))
cup-loop∙ n = cup-loop n , cup-loop-zero n

cup-loop-equivalence : (n : ℕ)
  → EM ℤ/2 n ≃ typ (Ω (EM∙ ℤ/2 (suc n)))
cup-loop-equivalence n = compEquiv (cup-circle-equivalence n)
  (isoToEquiv circle-loop-iso)

cup-loop-pointed-equivalence : (n : ℕ)
  → EM∙ ℤ/2 n ≃∙ Ω (EM∙ ℤ/2 (suc n))
cup-loop-pointed-equivalence n = cup-loop-equivalence n , cup-loop-zero n

Sq∙ : (n i : ℕ) → i ≤ n → EM∙ ℤ/2 n →∙ EM∙ ℤ/2 (i +' n)
Sq∙ n i p = Sq n i p , Sq-zero n i p

stability-degree-map : (n i : ℕ)
  → EM∙ ℤ/2 (suc (i +' n)) →∙ EM∙ ℤ/2 (i +' suc n)
stability-degree-map n i = subst (EM ℤ/2) (linear-output-degree n i)
  , subst-EM-0ₖ (linear-output-degree n i)

Sq-circle-stability : (n i : ℕ) (p : i ≤ n) (q : i ≤ suc n)
  (a : EM ℤ/2 n)
  → Sq∙ (suc n) i q ∘∙ cup-circle n a
    ≡ stability-degree-map n i ∘∙ cup-circle (i +' n) (Sq n i p a)
Sq-circle-stability n i p q a =
  →∙Homogeneous≡ (isHomogeneousEM (i +' suc n)) (funExt λ s →
    Sq-linear n i p q (circle-generator .fst s) a
      (circle-generator-square-zero s))

Sq-loop-stability-point : (n i : ℕ) (p : i ≤ n) (q : i ≤ suc n)
  (a : EM ℤ/2 n)
  → Ω→ (Sq∙ (suc n) i q) .fst (cup-loop n a)
    ≡ Ω→ (stability-degree-map n i) .fst (cup-loop (i +' n) (Sq n i p a))
Sq-loop-stability-point n i p q a =
  sym (circle-loop-natural (Sq∙ (suc n) i q) (cup-circle n a))
  ∙ cong circle-loop (Sq-circle-stability n i p q a)
  ∙ circle-loop-natural (stability-degree-map n i)
      (cup-circle (i +' n) (Sq n i p a))

Sq-loop-stability : (n i : ℕ) (p : i ≤ n) (q : i ≤ suc n)
  → Ω→ (Sq∙ (suc n) i q) ∘∙ cup-loop∙ n
    ≡ Ω→ (stability-degree-map n i) ∘∙ (cup-loop∙ (i +' n) ∘∙ Sq∙ n i p)
Sq-loop-stability n i p q =
  →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt (Sq-loop-stability-point n i p q))

-- A suspension representative obtained from the specified equivalence.
-- It is defined on the actual suspension HIT and is functorial in its
-- input map by construction.
cup-suspend : {A : Pointed ℓ} (n : ℕ)
  → (A →∙ EM∙ ℤ/2 n) → Susp∙ (typ A) →∙ EM∙ ℤ/2 (suc n)
cup-suspend n f = Iso.fun ΩSuspAdjointIso (cup-loop∙ n ∘∙ f)

private
  -- The universe-polymorphic form of the existing actual adjunction's
  -- target naturality, proved by pointed path induction.
  adjoint-target : {X : Pointed ℓ} {Y : Pointed ℓ'} {Z : Pointed ℓ''}
    (u : X →∙ Ω Y) (v : Y →∙ Z)
    → v ∘∙ Iso.fun ΩSuspAdjointIso u
      ≡ Iso.fun ΩSuspAdjointIso (Ω→ v ∘∙ u)
  adjoint-target {X = X} {Y = Y} {Z = Z} u = →∙J
    (λ z v → v ∘∙ Iso.fun ΩSuspAdjointIso u
      ≡ Iso.fun ΩSuspAdjointIso (Ω→ v ∘∙ u))
    (λ V → ΣPathP
      ((funExt λ
        { north → refl
        ; south → refl
        ; (merid x j) → λ i → rUnit (cong V (u .fst x)) i j })
        , sym (rUnit refl)))

Sq-suspension-stability : {A : Pointed ℓ}
  (n i : ℕ) (p : i ≤ n) (q : i ≤ suc n) (f : A →∙ EM∙ ℤ/2 n)
  → Sq∙ (suc n) i q ∘∙ cup-suspend n f
    ≡ stability-degree-map n i ∘∙ cup-suspend (i +' n) (Sq∙ n i p ∘∙ f)
Sq-suspension-stability n i p q f =
  adjoint-target (cup-loop∙ n ∘∙ f) (Sq∙ (suc n) i q)
  ∙ cong (Iso.fun ΩSuspAdjointIso)
      (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ a → Sq-loop-stability-point n i p q (f .fst a)))
  ∙ sym (adjoint-target (cup-loop∙ (i +' n) ∘∙ (Sq∙ n i p ∘∙ f))
      (stability-degree-map n i))
