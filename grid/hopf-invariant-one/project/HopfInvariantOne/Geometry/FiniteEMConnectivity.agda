{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMConnectivity where

-- Actual finite EM-coordinate bounds imply connectivity and the actual
-- layer cohomology comparison range.  The finite truncation/product
-- interchange used below is a proved finite-choice theorem, not an
-- assumed axiom of choice for arbitrary types.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomFun∙)
import Cubical.Axiom.Choice as Finite
open import HopfInvariantOne.Geometry.FiniteEMTower
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
import HopfInvariantOne.Geometry.LayerEvaluationConnectivity as LE

private
  variable
    ℓ : Level

connected-type-≤ : {A : Type ℓ} (n m : ℕ) → n ≤ m
  → isConnected m A → isConnected n A
connected-type-≤ n m (k , equal) connected = isConnectedSubtr n k
  (subst (λ j → isConnected j _) (sym equal) connected)

finite-product-connected : {count : ℕ} (n : ℕ) (B : Fin count → Type ℓ)
  → ((j : Fin count) → isConnected n (B j))
  → isConnected n ((j : Fin count) → B j)
finite-product-connected {count = count} n B connected = isOfHLevelRespectEquiv 0
  (invEquiv (_ , Finite.FinSatAC n count B)) (isContrΠ connected)

product-connected : (L : EMCoordinates) (n : ℕ)
  → ((j : Fin (EMCoordinates.count L)) → n ≤ suc (EMCoordinates.degree L j))
  → isConnected n (typ (EMProduct L))
product-connected L n bound = finite-product-connected n
  (λ j → EM ℤ/2 (EMCoordinates.degree L j))
  (λ j → connected-type-≤ n (suc (EMCoordinates.degree L j)) (bound j)
    (isConnectedEM (EMCoordinates.degree L j)))

module StageConnectivity {X : Pointed₀} {L : EMCoordinates}
  (observations : Observations X L) where
  module S = Stage observations

  projection-connected : (n : ℕ)
    → ((j : Fin (EMCoordinates.count L)) → n ≤ EMCoordinates.degree L j)
    → isConnectedFun n (S.projection .fst)
  projection-connected n bound x = isConnectedRetractFromIso n
    (invIso (fiberProjIso (typ X) (λ x → S.q .fst x ≡ pt (EMProduct L)) x))
    (isConnectedPath n (product-connected L (suc n) (λ j → suc-≤-suc (bound j)))
      (S.q .fst x) (pt (EMProduct L)))

  next-connected : (n : ℕ) → isConnected n (typ X)
    → ((j : Fin (EMCoordinates.count L)) → n ≤ EMCoordinates.degree L j)
    → isConnected n (typ S.next)
  next-connected n connected-source bound = connected-sigma n connected-source
    (λ x → isConnectedPath n
      (product-connected L (suc n) (λ j → suc-≤-suc (bound j)))
      (S.q .fst x) (pt (EMProduct L)))

  module Range (n m : ℕ)
    (connected-source : isConnected (suc n) (typ X))
    (fiber-bound : (j : Fin (EMCoordinates.count L)) → suc n ≤ EMCoordinates.degree L j)
    (map-bound : (j : Fin (EMCoordinates.count L)) → suc m ≤ EMCoordinates.degree L j)
    (simple-bound : (j : Fin (EMCoordinates.count L)) → 2 ≤ EMCoordinates.degree L j) where

    private
      module E = LE.Evaluation S.q
      module R = E.Range n m (next-connected (suc n) connected-source fiber-bound)
        (projection-connected (suc m) map-bound)
      product-simply-connected = product-connected L 3 (λ j → suc-≤-suc (simple-bound j))

    layer-cohomology-equivalence : (G : AbGroup ℓ-zero) (d : ℕ) → d ≤ n + m
      → AbGroupEquiv (coHomRedGr d G (EMProduct L)) (coHomRedGr d G E.E.layer)
    layer-cohomology-equivalence G d bound = R.cohomology-equivalence G d bound
      product-simply-connected

    layer-cohomology-is-actual-pullback : (G : AbGroup ℓ-zero) (d : ℕ) (bound : d ≤ n + m)
      → layer-cohomology-equivalence G d bound .fst .fst
        ≡ coHomFun∙ {G = G} d S.layer-evaluation
    layer-cohomology-is-actual-pullback G d bound = refl
