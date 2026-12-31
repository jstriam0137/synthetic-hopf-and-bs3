{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PositiveStableFiniteness where

-- Evaluate each positive stable stem at an odd sphere in its
-- stable range. The result includes a natural cardinal and the
-- finite-generation inputs for any subsequent stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (compEquiv; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _·_)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; compGroupEquiv)
open import StableStems.Range using (module Stem)
open import GeneratedFrames using (Generated)
open import StableInduction using (V; generate)
open import FiniteStableGroups using (Inputs)
open import FiniteHomotopy using (approximate)
open import BoundedSuspension using (Bounded; along)
open import OddSphereFiniteness using (Sphere; module Odd)

module At (t : ℕ) where
  module A = Stem (suc t)
  private
    at-odd : A.G t ≡ Sphere (t · 2) t
    at-odd = cong₂ (λ j m → π'Gr j (S₊∙ m)) solveℕ! solveℕ!

    path : (k : ℕ) → GroupEquiv (Sphere (t · 2) t) (A.G k)
    path k = subst (λ G → GroupEquiv G (A.G k)) at-odd
      (compGroupEquiv (invGroupEquiv (A.stabilize t)) (A.stabilize k))

  abstract
    bounded : (k : ℕ) → Bounded (A.G k)
    bounded k = along (path k) (Odd.bounded t t)

    finite : (k : ℕ) → isFinSet (fst (A.G k))
    finite k = fst q , T.map (compEquiv (invEquiv (fst (path k)))) (snd q)
      where
      q : isFinSet (fst (Sphere (t · 2) t))
      q = Odd.finite t t

abstract
  inputs : (r : ℕ) → Inputs r
  inputs r s _ = approximate (At.finite s 0)

  generated : (r : ℕ) → Generated (V r)
  generated r = generate r (inputs r)
