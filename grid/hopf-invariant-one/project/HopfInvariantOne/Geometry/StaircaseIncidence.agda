{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.StaircaseIncidence where

-- At every finite length each projection is either incident to the
-- selected overlap (first or second endpoint), or is one of the
-- recursively described nonincident slots.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum.Base using (_⊎_) renaming (inl to left; inr to right)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)
open import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths using (Edges)

first : (n : ℕ) → Slot n
first zero = tt
first (suc n) = left tt

data Touch : (n : ℕ) → Slot n → Edges n → Type₀ where
  before : {n : ℕ} → Touch (suc n) (left tt) (left tt)
  after : {n : ℕ} → Touch (suc n) (right (first n)) (left tt)
  inner : {n : ℕ} {k : Slot n} {e : Edges n} → Touch n k e → Touch (suc n) (right k) (right e)

data Miss : (n : ℕ) → Slot n → Edges n → Type₀ where
  head : {n : ℕ} (e : Edges n) → Miss (suc n) (left tt) (right e)
  past : {n : ℕ} (k : Slot n) → Miss (suc (suc n)) (right (right k)) (left tt)
  later : {n : ℕ} {k : Slot n} {e : Edges n} → Miss n k e → Miss (suc n) (right k) (right e)

decide : (n : ℕ) (k : Slot n) (e : Edges n) → Touch n k e ⊎ Miss n k e
decide (suc n) (left tt) (left tt) = left before
decide (suc n) (left tt) (right e) = right (head e)
decide (suc zero) (right tt) (left tt) = left after
decide (suc (suc n)) (right (left tt)) (left tt) = left after
decide (suc (suc n)) (right (right k)) (left tt) = right (past k)
decide (suc n) (right k) (right e) with decide n k e
... | left t = left (inner t)
... | right m = right (later m)
