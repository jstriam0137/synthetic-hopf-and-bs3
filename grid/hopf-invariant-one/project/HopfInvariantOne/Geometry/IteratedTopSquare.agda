{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedTopSquare where

-- Positive unreduced square detection passes to reduced cohomology
-- and survives every suspension of the literal attaching map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat hiding (iter)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (suspFun)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Cohomology.EilenbergMacLane.Base
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (SqRed)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness; suspend-attachment)

open PlusBis

forget : (A : Pointed₀) (n : ℕ) → coHomRed n ℤ/2 A → coHom n ℤ/2 (typ A)
forget A n = ST.map fst

forget-Sq : (A : Pointed₀) (n i : ℕ) (p : i ≤ n) (x : coHomRed n ℤ/2 A)
  → forget A (i +' n) (SqRed n i p x) ≡ SqH n i p (forget A n x)
forget-Sq A n i p = ST.elim (λ _ → ST.isSetPathImplicit) (λ f → refl)

unreduced : (A : Pointed₀) (k i : ℕ) (p : i ≤ suc k) (x : coHom (suc k) ℤ/2 (typ A))
  → ¬ (SqH (suc k) i p x ≡ 0ₕ _) → Witness A (suc k) i p
unreduced A k i p x nz = y , λ eq → nz (cong (SqH (suc k) i p) (sym (retEq e x))
  ∙ sym (forget-Sq A (suc k) i p y) ∙ cong (forget A _) eq)
  where
  e = coHom≅coHomRed k ℤ/2 A .fst
  y = e .fst x

module SphereMap (s t : ℕ) (f : S₊ (suc s) → S₊ (suc t)) where
  iter : (r : ℕ) → S₊ (suc (r + s)) → S₊ (suc (r + t))
  iter zero = f
  iter (suc r) = suspFun (iter r)

  pointed : (r : ℕ) → S₊∙ (2 + (r + s)) →∙ S₊∙ (2 + (r + t))
  pointed r = iter (suc r) , refl

  module Square (d i : ℕ) (p : i ≤ d) (w : Witness (cofib∙ f) d i p) where
    bound : (r : ℕ) → i ≤ r + d
    bound zero = p
    bound (suc r) = ≤-trans (bound r) ≤-sucℕ
    persists : (r : ℕ) → Witness (cofib∙ (iter r)) (r + d) i (bound r)
    persists zero = w
    persists (suc r) = suspend-attachment (iter r) (r + d) i (bound r) (bound (suc r)) (persists r)
