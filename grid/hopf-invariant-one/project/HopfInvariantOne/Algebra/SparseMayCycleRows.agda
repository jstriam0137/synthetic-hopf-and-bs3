{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseMayCycleRows where

-- All eleven forbidden source coordinates vanish on every genuine
-- cycle for the first May differential in the sparse tridegree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (false)
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.SparseMayProbeColumns as Cols
import HopfInvariantOne.Algebra.SparseFiniteCutProbes as F

module Construction (r p : ℕ) where
  private
    module Col = Cols.Construction r p
    module S = Col.Source
  module Q = E₂.InDegree.Page Col.d (suc p) 1
  vector : Q.Cycles .fst → S.Basis.Total .fst
  vector z = invEq (S.equivalence .fst) (z .fst)
  abstract
    silent : (z : Q.Cycles .fst) (q : F.Probe) → Col.Row.Read.read q .fst (vector z) ≡ false
    silent z q = Col.Row.Calculated.on-cycle q (z .fst) (z .snd)
