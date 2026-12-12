{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.Third where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import CayleyDicksonPointedProjection using (projection-pointed)
import MixedCayleyDicksonGenerator as Base
import StableStems.Range as Range

module R = Range.Stem 3

-- At k = 0 this is π₈(S⁵). The generator is obtained by suspending
-- the specified Cayley–Dickson Hopf projection once and then k more times.
third-stem : (k : ℕ) → GroupEquiv (ℤGroup/ 24) (R.G k)
third-stem k = compGroupEquiv {F = ℤGroup/ 24} {G = R.G 0} {H = R.G k}
  Base.equivalence (R.stabilize k)

generator : (k : ℕ) → R.Representative k
generator = R.suspend (suspMap 6 projection-pointed)

third-stem-at-one : (k : ℕ) → fst (fst (third-stem k)) (1 , tt) ≡ ST.∣ generator k ∣₂
third-stem-at-one k = cong (fst (fst (R.stabilize k))) Base.at-one
  ∙ R.on-representative (suspMap 6 projection-pointed) k
