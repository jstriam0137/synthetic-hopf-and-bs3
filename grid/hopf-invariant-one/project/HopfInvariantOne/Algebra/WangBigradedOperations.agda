{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangBigradedOperations where

-- The four groups and the two product maps in each adjacent Leibniz
-- square, directly in normalized Milnor cobar cohomology.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as G
import HopfInvariantOne.Algebra.MilnorBigradedProduct as Product
import HopfInvariantOne.Algebra.MilnorBigradedNonvanishing as Named
import HopfInvariantOne.Algebra.MilnorDegreeReindex as Reindex

private
  side-degrees : (s : ℕ) → (s + s) + ((1 + (s + s)) + (s + s)) ≡ ((1 + s) + s) + ((s + s) + (s + s))
  side-degrees s = solveℕ!

module At (r : ℕ) where
  n = 3 + r
  j = 4 + r
  k = 5 + r
  private t = MP.twoPower
  target-degree = (1 + t n) + t n
  next-degree = (1 + t j) + t j
  pair-degree = target-degree + t k
  Source = BG.CohomologyPositive (t j) 0
  Target = BG.CohomologyPositive target-degree 2
  Next = BG.CohomologyPositive next-degree 2
  PairSource = BG.CohomologyPositive (t j + t k) 1
  PairTarget = BG.CohomologyPositive pair-degree 3
  h = G.class j
  expected = Named.word₃ 0 n n
  adjacent = Named.word₂ j k
  left : AbGroupHom Target PairTarget
  left = Product.Construction.leftLinear target-degree (t k) 2 0 (G.class k)
  right : AbGroupHom Next PairTarget
  right = compGroupHom (Product.Construction.rightLinear (t j) next-degree 0 2 (G.class j))
    (Reindex.Along.At.onHomologyHom (t j + next-degree) pair-degree (side-degrees (t n)) 3)
  left-computes : left .fst expected ≡ Named.word₄ 0 n n k
  left-computes = refl
