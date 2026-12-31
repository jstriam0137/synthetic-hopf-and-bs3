{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReadSuspensions where

-- Read a spectrum representative as an explicit iterate. Keeping
-- 'raise' at both endpoints avoids normalizing long suspension towers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Equiv using (retEq; invEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import SuspensionComposition using (S; raise; iterate; module Along)
open import JoinInterchange using (normalize-many)

abstract
  on-map : (n d k : ℕ) (f : S n →∙ S d) →
    fst (iterate n d k) ∣ f ∣₂ ≡ ∣ raise n d k f ∣₂
  on-map n d k f = Along.computes n d k f ∙ cong ∣_∣₂ (normalize-many n d k f)

  on-class : (n d k : ℕ) {X : Group₀} (e : GroupEquiv (π'Gr n (S d)) X) (f : S n →∙ S d) →
    fst (iterate n d k) (invEq (fst e) (fst (fst e) ∣ f ∣₂)) ≡ ∣ raise n d k f ∣₂
  on-class n d k e f = cong (fst (iterate n d k)) (retEq (fst e) ∣ f ∣₂) ∙ on-map n d k f
