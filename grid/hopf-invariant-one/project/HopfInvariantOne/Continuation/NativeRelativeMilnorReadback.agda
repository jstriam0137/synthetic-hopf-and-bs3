{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeRelativeMilnorReadback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
import HopfInvariantOne.Algebra.MilnorBigraded as N
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BarGeometricFormPullback as Eval
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.FiniteCofiberChartNaturality as Chart
import HopfInvariantOne.Geometry.ForwardBarRelativeRepresentative as Rep
import HopfInvariantOne.Geometry.ForwardBarTripleReader as Reader
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.RelativeComplexPresentation as Actual
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Continuation.DecodeFreeBarCycle as Decode

module At {X : Pointed₀} {A B C : EMCoordinates}
  (f : Observations X A) (g : Observations (Stage.next f) B) (h : Observations (Stage.next g) C)
  (range : G.Cutoffs) (s k w : ℕ) (l₀ : w ≤ 4 + k) (l₁ : w ≤ 3 + k) (l₂ : w ≤ 2 + k)
  (t : ℕ) (ok : t ≤ w) where
  private
    n = k + t
    module L = Full.Layer f (2 + n)
    module M = Full.Layer g (suc n)
    module U = Full.Layer h n
    module Z = H.Construction (Actual.At.source f g h n)
    module T = N.Cohomology t s
    module F = Bar.In range t
    module E₀ = Word.At range s (4 + k) w l₀ L.Q
    module E₁ = Word.At range (suc s) (3 + k) w l₁ M.Q
    module E₂ = Word.At range (suc (suc s)) (2 + k) w l₂ U.Q
  module From (c₀ : L.Coverage) (c₁ : M.Coverage) (c₂ : U.Coverage)
    (u : E₀.Values) (v : E₁.Values) (z : E₂.Values) where
    private
      module V = Reader.At.From f g h range s k w l₀ l₁ l₂ t ok c₀ c₁ c₂ u v z
      module R = Rep.At.From f g h range s k w l₀ l₁ l₂ t ok c₀ c₁ c₂ u v z
      module P = Eval.At.From range (suc s) (3 + k) w l₁ M.Q v t ok
      module Q = Chart.Cell.In g (suc n) c₁
    module Laws (p : V.First) (q : V.Second) (x : Z.Cycles .fst) where
      private
        module Y = R.With p q
        module I = Decode.At.From range t s (Y.representative x)
      cycle : T.Cycles .fst
      cycle = I.cycle
      abstract
        computes : V.Laws.read p q .fst (Z.class x) ≡ T.class cycle
        computes = Y.on-class x ∙ I.on-class
        evaluates : (y : F.B (suc s) .fst) →
          G.In.At.comparison range (suc s) t .fst .fst (cycle .fst) .fst y ≡
          binary .fst .fst (D.relative-evaluation (suc n) (Stage.projection g) (v t ok .fst y) .fst (x .fst))
        evaluates y = I.evaluates y
          ∙ cong (λ a → a .fst .fst (F.unit-leading (suc s) .fst y)) (Y.on-middle x)
          ∙ cong (binary .fst .fst) (P.on-unit (Q.read (x .fst)) y ∙ Q.computes (x .fst) (v t ok .fst y))
