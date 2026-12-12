{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhStemClient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import StemSeven.SeventhStem using (π₇ˢ; sphere≤7; K; AtOne)
open import BS3OctonionicExtension using (Extension)
import BS3Seventh as BS³
open import BS3OctonionicClutching public using (first-transport; second-transport; chart-square)
import StableStems.SeventhRange as Range

seventh : GroupEquiv (ℤGroup/ 240) (π₇ˢ sphere≤7)
seventh = BS³.seventh-stem

image-of-one : fst (fst seventh) (1 , tt) ≡ BS³.Calculation.candidate
image-of-one = BS³.seventh-one

seventh-range : (k : ℕ) → GroupEquiv (ℤGroup/ 240) (Range.R.G k)
seventh-range = Range.seventh-stem

unstable : GroupEquiv (ℤGroup/ 120) (π'Gr 13 (S₊∙ 7))
unstable = BS³.Calculation.sphere-seven

test-bs³-projection : AtOne K BS³.σ ≃ ((¬ Extension 80) × (¬ Extension 48))
test-bs³-projection = BS³.generator-criterion
