{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeRightBarCap where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.MilnorBigraded as N
import HopfInvariantOne.Algebra.MilnorBigradedMultiplication as Cup
import HopfInvariantOne.Geometry.ActualOperationBarDuality as Adjoint
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Continuation.ActualBarFinitePoints as Finite
import HopfInvariantOne.Continuation.FiniteChartedCap as Generic

module At (range : G.Cutoffs) (i j : ℕ) (β : N.N j 1 .fst) where
  private
    d = i + j
    module S = Bar.In range d using (B; boundary; free-leading; differential)
    module T = Bar.In range i using (B; boundary; free-leading; differential)
    chart = G.In.At.comparison range
    ar : ℕ → ℕ
    ar p = p + 1
    module C = Generic.At (λ p → S.B (ar p)) T.B (N.N i) (λ p → N.N d (ar p))
      (λ p → Finite.At.Index range p i) (λ p → Finite.At.finite range p i) (λ p → Finite.At.chart range p i)
      (λ p → chart p i) (λ p → chart (ar p) d) (λ p → Cup.leftLinear i j p 1 β)
  open C public using (reduced; full; paired)
  module Cycle (closed : N.d j 1 .fst β ≡ AbGroupStr.0g (N.N j 2 .snd)) where
    private
      module D = C.Cycle (λ p → S.boundary (ar p)) T.boundary (N.d i) (λ p → N.d d (ar p))
        (λ p → Adjoint.At.dual-chain range p i) (λ p → Adjoint.At.dual-chain range (ar p) d)
        (λ p α → Cup.with-right-cocycle i j p 1 α β closed) (λ p → Adjoint.Points.separates range p i)
    open D public using (chain)
    abstract
      full-chain : (p : ℕ) (z : S.free-leading (suc (ar p)) .fst) →
        T.differential p .fst (full (suc p) .fst z) ≡ full p .fst (S.differential (ar p) .fst z)
      full-chain p (x , y) t = D.chain p x t , D.second p x y t
