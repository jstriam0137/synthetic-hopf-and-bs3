{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenBinary where

-- Unconditional upper bound on the full 2-primary subgroup.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StableStems.Range using (module Stem)
open import StemThree.FiniteFamilyBound using (Bound)
open import FifteenGenerated using (V; generated)
open import FifteenBinaryEstimate using (quotient)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import DyadicPowers using (module Op)
import BoundedPrimary

module Test = BoundedPrimary.For V 6
module Result = Test.Bounded.Finite (quotient 7 Test.q Test.exponent) generated
open Test public using (K; L; D; Q)
open Result public using (comparison; no-torsion)

-- K is the kernel of 64, L the image of 64. Doubling on L is an
-- equivalence. The splitting map is addition of the two inclusions.
abstract
  bound : Bound 64 (fst K)
  bound = Result.bound

  splitting : GroupEquiv (DirProd K L) (Stem.G 15 0)
  splitting = Result.splitting

  double-on-complement : GroupEquiv L L
  double-on-complement = Result.twice

  halves : Op.Halves L
  halves x = T.∣ invEq (fst Result.twice) x ,
    Σ≡Prop (λ _ → T.squash₁) (cong fst (secEq (fst Result.twice) x)) ∣₁

  all-binary : (k : ℕ) (x : fst (Stem.G 15 0)) → D k x ≡ GroupStr.1g (snd (Stem.G 15 0)) →
    D 6 x ≡ GroupStr.1g (snd (Stem.G 15 0))
  all-binary = Result.torsion
