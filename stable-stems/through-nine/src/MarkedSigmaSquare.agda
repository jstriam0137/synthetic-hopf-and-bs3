{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedSigmaSquare where

-- A specified square in stem 14 at every stable sphere (dimension
-- 16 + k), with exact order 2 and a marked cyclic subgroup. This
-- client does not assert a computation of the whole fourteenth stem.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isMono)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import HigherStems.SigmaSquare public using
  (σ²; value; marked-product; marked-product-one; twice-marked-composite;
   three-suspensions; twice-σ²; representative; class; stabilizes; twice;
   module R; module Seven)
open import HigherStems.SigmaSquareDetection public using (nonzero; nonzero-at)
import HigherStems.OrderTwoSubgroup as Subgroup

private module At (k : ℕ) = Subgroup.At (R.G k) (class k) (twice k) (nonzero-at k)

marked-subgroup : (k : ℕ) → GroupHom (ℤGroup/ 2) (R.G k)
marked-subgroup k = At.hom k

subgroup-injective : (k : ℕ) → isMono (marked-subgroup k)
subgroup-injective k = At.distinct k

subgroup-at-one : (k : ℕ) → fst (marked-subgroup k) (1 , tt) ≡ class k
subgroup-at-one k = At.at-one k
