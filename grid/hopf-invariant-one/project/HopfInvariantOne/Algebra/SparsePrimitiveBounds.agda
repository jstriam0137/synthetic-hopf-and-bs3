{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparsePrimitiveBounds where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.SparseThirdLineBound as Sparse
import HopfInvariantOne.Algebra.SparseTripleIndex as Index

import HopfInvariantOne.Algebra.MayPrimitiveBounds as Generic

module Construction (r : ℕ) where
  private
    eight-not-seven : (s : ℕ) → ¬ ((8 + s) ≡ 7)
    eight-not-seven s eq = N.snotz (N.inj-m+ {m = 7} {l = 1 + s} {n = 0} eq)
    six-not-seven : ¬ (6 ≡ 7)
    six-not-seven eq = N.znots (N.inj-m+ {m = 6} {l = 0} {n = 1} eq)
  private module B = Generic.InDegree (Index.sparseDegree r)
  abstract
    high : B.High
    high s = Sparse.Construction.outside-seven r (4 + s) (eight-not-seven s)
    six : B.Six
    six = Sparse.Construction.outside-seven r 2 six-not-seven
    seven : B.Seven
    seven = Sparse.Construction.unique-nonzero r 3
  bounds : B.Bounds
  bounds = high , six , seven
