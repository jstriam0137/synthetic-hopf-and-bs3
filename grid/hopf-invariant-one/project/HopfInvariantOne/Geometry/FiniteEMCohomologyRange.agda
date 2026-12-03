{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMCohomologyRange where

-- Actual finite EM products and actual cofiber layers, with their
-- coordinate cohomology groups and actual Steenrod operations in range.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.FiniteEMTower
open import HopfInvariantOne.Geometry.FiniteEMConnectivity
open import HopfInvariantOne.Geometry.FiniteProductCohomologyRange
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (SqRed)
open import HopfInvariantOne.Geometry.ReducedSquareNaturality

open PlusBis

module Coordinates (L : EMCoordinates) (k : ℕ)
  (degree-bound : (j : Fin (EMCoordinates.count L)) → suc k ≤ EMCoordinates.degree L j) where

  family : Fin (EMCoordinates.count L) → Pointed₀
  family j = EM∙ ℤ/2 (EMCoordinates.degree L j)

  connected : (j : Fin (EMCoordinates.count L)) → isConnected (2 + k) (typ (family j))
  connected j = connected-type-≤ (2 + k) (suc (EMCoordinates.degree L j))
    (suc-≤-suc (degree-bound j)) (isConnectedEM (EMCoordinates.degree L j))

  private
    range-bound : (d : ℕ) → d ≤ k + k → 2 + d ≤ suc k + suc k
    range-bound d bound = subst (2 + d ≤_) (sym (cong suc (+-suc k k)))
      (suc-≤-suc (suc-≤-suc bound))

  equivalence : ∀ {ℓ} (G : AbGroup ℓ) (d : ℕ) → d ≤ k + k
    → AbGroupEquiv (coHomRedGr d G (EMProduct L))
      (ΠAbGroup (λ j → coHomRedGr d G (family j)))
  equivalence G d bound = Comparison.finite-cohomology-equivalence G d k (range-bound d bound)
    (EMCoordinates.count L) family connected

  coordinate-computation : ∀ {ℓ} (G : AbGroup ℓ) (d : ℕ) (bound : d ≤ k + k)
    (x : coHomRed d G (EMProduct L)) (j : Fin (EMCoordinates.count L))
    → equivalence G d bound .fst .fst x j
      ≡ coHomFun∙ d (coordinate-inclusion family j) x
  coordinate-computation G d bound = Comparison.coordinate-computation G d k (range-bound d bound)
    (EMCoordinates.count L) family connected

  squares-coordinatewise : (n i : ℕ) (p : i ≤ n)
    (bound : n ≤ k + k) (output-bound : i +' n ≤ k + k)
    (x : coHomRed n ℤ/2 (EMProduct L))
    → equivalence ℤ/2 (i +' n) output-bound .fst .fst (SqRed n i p x)
      ≡ (λ j → SqRed n i p (equivalence ℤ/2 n bound .fst .fst x j))
  squares-coordinatewise n i p bound output-bound x = funExt λ j →
    coordinate-computation ℤ/2 (i +' n) output-bound (SqRed n i p x) j
    ∙ SqRed-natural n i p (coordinate-inclusion family j) x
    ∙ cong (SqRed n i p) (sym (coordinate-computation ℤ/2 n bound x j))

module Layer {X : Pointed₀} {L : EMCoordinates}
  (observations : Observations X L) (k : ℕ)
  (connected-source : isConnected (2 + k) (typ X))
  (degree-bound : (j : Fin (EMCoordinates.count L)) → 2 + k ≤ EMCoordinates.degree L j) where

  module S = Stage observations
  module C = StageConnectivity observations
  module R = C.Range (suc k) (suc k) connected-source degree-bound degree-bound
    (λ j → ≤-trans (k , +-comm k 2) (degree-bound j))
  module P = Coordinates L (suc k) degree-bound

  layer : Pointed₀
  layer = cofib∙ (S.projection .fst)

  equivalence : (G : AbGroup ℓ-zero) (d : ℕ) → d ≤ suc k + suc k
    → AbGroupEquiv (coHomRedGr d G layer)
      (ΠAbGroup (λ j → coHomRedGr d G (P.family j)))
  equivalence G d bound = compGroupEquiv
    (invGroupEquiv (R.layer-cohomology-equivalence G d bound)) (P.equivalence G d bound)

  inverse-evaluation-squares : (n i : ℕ) (p : i ≤ n)
    (bound : n ≤ suc k + suc k) (output-bound : i +' n ≤ suc k + suc k)
    (x : coHomRed n ℤ/2 layer)
    → invEq (R.layer-cohomology-equivalence ℤ/2 (i +' n) output-bound .fst) (SqRed n i p x)
      ≡ SqRed n i p (invEq (R.layer-cohomology-equivalence ℤ/2 n bound .fst) x)
  inverse-evaluation-squares n i p bound output-bound x =
    sym (retEq out left)
    ∙ cong (invEq out)
      (secEq out (SqRed n i p x)
        ∙ sym (SqRed-natural n i p S.layer-evaluation y ∙ cong (SqRed n i p) (secEq input x)))
    ∙ retEq out right
    where
    input = R.layer-cohomology-equivalence ℤ/2 n bound .fst
    out = R.layer-cohomology-equivalence ℤ/2 (i +' n) output-bound .fst
    y = invEq input x
    left = invEq out (SqRed n i p x)
    right = SqRed n i p y

  squares-coordinatewise : (n i : ℕ) (p : i ≤ n)
    (bound : n ≤ suc k + suc k) (output-bound : i +' n ≤ suc k + suc k)
    (x : coHomRed n ℤ/2 layer)
    → equivalence ℤ/2 (i +' n) output-bound .fst .fst (SqRed n i p x)
      ≡ (λ j → SqRed n i p (equivalence ℤ/2 n bound .fst .fst x j))
  squares-coordinatewise n i p bound output-bound x =
    cong (P.equivalence ℤ/2 (i +' n) output-bound .fst .fst)
      (inverse-evaluation-squares n i p bound output-bound x)
    ∙ P.squares-coordinatewise n i p bound output-bound
      (invEq (R.layer-cohomology-equivalence ℤ/2 n bound .fst) x)
