{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfStable.StableTowers where

-- All successive suspensions of an already stable Hopf class.
-- This proves a compatible tower of actual group equivalences; it does
-- not introduce a separate colimit definition of stable homotopy groups.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ')
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfStable.StableSuspension as Stable
open import HopfStable.OrderTransport
open import HopfStable.QuaternionicOrder using (HasExactOrder)

module Tower (r : ℕ) where
  Stage : ℕ → Group₀
  Stage k = π'Gr (k + suc (r + r)) (S₊∙ (suc (k + suc r)))

  module Step (k : ℕ) = Stable.Later r k

  stage-equivalence : (k : ℕ) → GroupEquiv (Stage 0) (Stage k)
  stage-equivalence zero = idGroupEquiv
  stage-equivalence (suc k) =
    compGroupEquiv (stage-equivalence k) (Step.suspension-equivalence k)

  actual-suspension : (k : ℕ) → fst (Stage k) → fst (Stage (suc k))
  actual-suspension k = suspMapπ' (k + suc (r + r))

  module Class (initial : fst (Stage 0)) where
    class : (k : ℕ) → fst (Stage k)
    class zero = initial
    class (suc k) = actual-suspension k (class k)

    equivalence-carries-class : (k : ℕ)
      → equivFun (fst (stage-equivalence k)) initial ≡ class k
    equivalence-carries-class zero = refl
    equivalence-carries-class (suc k) =
      cong (equivFun (fst (Step.suspension-equivalence k)))
        (equivalence-carries-class k)
      ∙ Step.suspension-is-actual-map k (class k)

    order-persists : (n : ℕ) → HasExactOrder (Stage 0) n initial
      → (k : ℕ) → HasExactOrder (Stage k) n (class k)
    order-persists n order k =
      subst (HasExactOrder (Stage k) n) (equivalence-carries-class k)
        (equivalence-preserves-order (Stage 0) (Stage k)
          (stage-equivalence k) n initial order)

  -- Extend any coordinate equivalence at the first stable stage.
  module Coordinates (C : Group₀) (initial-coordinate : GroupEquiv (Stage 0) C) where
    coordinate : (k : ℕ) → GroupEquiv (Stage k) C
    coordinate k = compGroupEquiv
      (invGroupEquiv (stage-equivalence k)) initial-coordinate

    coordinate-commutes : (k : ℕ) (x : fst (Stage k))
      → equivFun (fst (coordinate (suc k))) (actual-suspension k x)
        ≡ equivFun (fst (coordinate k)) x
    coordinate-commutes k x =
      cong (equivFun (fst (coordinate (suc k))))
        (sym (Step.suspension-is-actual-map k x))
      ∙ cong (equivFun (fst initial-coordinate))
        (cong (invEq (fst (stage-equivalence (suc k))))
           (sym (cong (equivFun (fst (Step.suspension-equivalence k)))
             (secEq (fst (stage-equivalence k)) x)))
         ∙ retEq (fst (stage-equivalence (suc k)))
             (invEq (fst (stage-equivalence k)) x))

    coordinate-of-class : (initial : fst (Stage 0)) (k : ℕ)
      → equivFun (fst (coordinate k)) (Class.class initial k)
        ≡ equivFun (fst initial-coordinate) initial
    coordinate-of-class initial k =
      cong (equivFun (fst (coordinate k)))
        (sym (Class.equivalence-carries-class initial k))
      ∙ cong (equivFun (fst initial-coordinate))
          (retEq (fst (stage-equivalence k)) initial)

module Complex = Tower 1
module Quaternionic = Tower 3
module Octonionic = Tower 7
