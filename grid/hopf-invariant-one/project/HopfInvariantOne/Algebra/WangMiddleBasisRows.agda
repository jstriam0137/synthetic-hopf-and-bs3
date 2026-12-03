{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangMiddleBasisRows where

-- Exhaustive sparse row tables on the actual E₁ count-vector basis at
-- weight 2k−1. The order of each original word is retained throughout.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _≡ᵇ_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Bool.Base using (Bool; true; false; _⊕_)
open import Cubical.Data.Bool.Properties using (⊕-identityʳ)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.WangMiddleColumns as Col
import HopfInvariantOne.Algebra.WangMiddleRowTables as Rows
import HopfInvariantOne.Algebra.WangMiddleProjectedRows as Proj
import HopfInvariantOne.Algebra.WangMiddleCoordinateLaws as Laws
import HopfInvariantOne.Algebra.WangMiddleWindowEndpoints as End
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
import HopfInvariantOne.Algebra.WangMiddleFiniteCuts as F
import HopfInvariantOne.Algebra.WangExceptionalCutRows as Cut
import HopfInvariantOne.Algebra.MayEndpointBasisRows as Table
import HopfInvariantOne.Algebra.SparseEdgeResidues as R

private
  shift : (n a b : ℕ) → n + (a + b) ≡ b + (n + a)
  shift n a b = solveℕ!

module At (d r : ℕ) (degree : d ≡ Family.At.d (suc r)) where
  module C = Col.At d r degree
  private
    module A = Family.At (suc r)
    k = 5 + r
    p = 7 + (r + r)
  module Base where
    module S = Rows.PairRow (2 + r)
    module V = S.V
    module Row = Table.Construction d p 2 V.G.G.project S.q
    private
      high : V.k ≡ k
      high = End.endpoint 0 0 (2 + r)
      value : Col.Label → Bool
      value = λ l → Laws.flag Col.fork l ⊕ Laws.flag Col.pair l
      raw : (l : Col.Label) (o : R.Order) → C.Valid l → V.G.measure S.q o (A.edges (Col.family l)) ≡ value l
      raw Col.fork o _ = cong (λ v → V.G.measure S.q o (F.fork v)) (sym high) ∙ S.fork o
      raw Col.pair o _ = cong (λ v → V.G.measure S.q o (F.left 2 v)) (sym high) ∙ S.pair o
      raw (Col.left n) o lt = cong (λ v → V.G.measure S.q o (F.left (3 + n) v)) (sym high) ∙ S.path o Proj.left n (subst ((3 + n) <_) (sym high) lt)
      raw (Col.right n) o lt = cong (λ v → V.G.measure S.q o (F.right (3 + n) v)) (sym high) ∙ S.path o Proj.right n (subst ((3 + n) <_) (sym high) lt)
    table : (i : _) → Row.energy i ≡ value (C.label i)
    table i = cong (V.G.measure S.q R.abc) (C.ordered i .snd) ∙ raw (C.label i) (C.ordered i .fst) (C.valid i)

  module Triple (a : ℕ) (lt : 3 + a < k) where
    b = lt .fst
    module S = Rows.TripleRow a b
    module V = S.V
    module Row = Table.Construction d p 2 V.G.G.project S.q
    private
      high : V.k ≡ k
      high = End.endpoint 1 a b ∙ shift 4 a b ∙ lt .snd
      center : V.G.emb 3 ≡ 3 + a
      center = End.center 0 a b
      value : Col.Label → Bool
      value = λ l → Laws.flag Col.fork l ⊕ (Laws.flag (Col.left a) l ⊕ Laws.flag (Col.right a) l)
      raw : (l : Col.Label) (o : R.Order) → C.Valid l → V.G.measure S.q o (A.edges (Col.family l)) ≡ value l
      raw Col.fork o _ = cong (λ v → V.G.measure S.q o (F.fork v)) (sym high) ∙ S.fork o
      raw Col.pair o _ = cong (λ v → V.G.measure S.q o (F.left 2 v)) (sym high) ∙ S.pair o
      raw (Col.left n) o bound = cong (λ v → V.G.measure S.q o (F.left (3 + n) v)) (sym high)
        ∙ S.path o Proj.left n (subst ((3 + n) <_) (sym high) bound)
        ∙ cong ((3 + n) ≡ᵇ_) center ∙ sym (⊕-identityʳ (n ≡ᵇ a))
      raw (Col.right n) o bound = cong (λ v → V.G.measure S.q o (F.right (3 + n) v)) (sym high)
        ∙ S.path o Proj.right n (subst ((3 + n) <_) (sym high) bound) ∙ cong ((3 + n) ≡ᵇ_) center
    table : (i : _) → Row.energy i ≡ value (C.label i)
    table i = cong (V.G.measure S.q R.abc) (C.ordered i .snd) ∙ raw (C.label i) (C.ordered i .fst) (C.valid i)

  module Adjacent (a : ℕ) (lt : 4 + a < k) where
    b = lt .fst
    module S = Rows.AdjacentRow a b
    module V = S.V
    module Row = Table.Construction d p 2 V.G.G.project S.q
    private
      high : V.k ≡ k
      high = End.endpoint 2 a b ∙ shift 5 a b ∙ lt .snd
      value : Col.Label → Bool
      value = λ l → Laws.flag (Col.left a) l ⊕ Laws.flag (Col.left (suc a)) l
      raw : (l : Col.Label) (o : R.Order) → C.Valid l → V.G.measure S.q o (A.edges (Col.family l)) ≡ value l
      raw Col.fork o _ = cong (λ v → V.G.measure S.q o (F.fork v)) (sym high) ∙ S.fork o
      raw Col.pair o _ = cong (λ v → V.G.measure S.q o (F.left 2 v)) (sym high) ∙ S.pair o
      raw (Col.left n) o bound = cong (λ v → V.G.measure S.q o (F.left (3 + n) v)) (sym high)
        ∙ S.left o n (subst ((3 + n) <_) (sym high) bound)
        ∙ cong₂ _⊕_ (cong ((3 + n) ≡ᵇ_) (End.center 1 a b)) (cong ((3 + n) ≡ᵇ_) (End.next a b))
      raw (Col.right n) o bound = cong (λ v → V.G.measure S.q o (F.right (3 + n) v)) (sym high)
        ∙ S.right o n (subst ((3 + n) <_) (sym high) bound)
    table : (i : _) → Row.energy i ≡ value (C.label i)
    table i = cong (V.G.measure S.q R.abc) (C.ordered i .snd) ∙ raw (C.label i) (C.ordered i .fst) (C.valid i)
