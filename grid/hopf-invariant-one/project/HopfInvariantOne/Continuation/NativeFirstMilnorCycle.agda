{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeFirstMilnorCycle where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
import HopfInvariantOne.Algebra.MilnorBigraded as N
open import HopfInvariantOne.Geometry.FiniteEMTower using (module Stage)
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Chain
import HopfInvariantOne.Geometry.FiniteBarRowReader as Reader
import HopfInvariantOne.Geometry.FiniteIntrinsicAdamsPage as Coverage
import HopfInvariantOne.Geometry.FiniteFirstMilnorRead as First
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.RelativeComplexPresentation as Actual
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Continuation.NativeRelativeMilnorReadback as Read

module At (b w : ℕ) (room : w ≤ suc b) (range : G.Cutoffs)
  (tower : Six.Window.SphereTower (suc b) w room) where
  private
    u = suc b
    module C = Chain.Window u w room range
    module L₀ = C.Row (tower .fst)
    module L₁ = C.Row (tower .snd .fst)
    module L₂ = C.Row (tower .snd .snd .fst)
    module I = Coverage.Window.Single u w room (tower .fst)
    module J = Coverage.Window.Single u w room (tower .snd .fst)
    module K = Coverage.Window.Single u w room (tower .snd .snd .fst)
    module T = First.Window.On b w room range tower
    module V = Rows.Window.On b w room range tower
  module From (choice : V.Comparison.Comparison) (t : ℕ) (ok : t ≤ w) where
    private
      k = 2 + u
      n = k + t
      module A = V.Chosen choice
      module Z = H.Construction (Actual.At.source I.F.obs J.F.obs K.F.obs n)
      module Q = N.Cohomology t 0
      module S = Reader.Window.Triple.From.In u w room range 2 tower 0 A.v0 A.v1 A.v2 A.law0 A.law1 t ok
      module R = Read.At.From I.F.obs J.F.obs K.F.obs range 0 k w L₀.ample L₁.ample L₂.ample t ok
        (I.complete (2 + n) t ok refl) (J.complete (suc n) t ok refl) (K.complete n t ok refl) A.v0 A.v1 A.v2
    module On (x : Z.Cycles .fst) where
      private module E = R.Laws (A.law0 t ok) (A.law1 t ok) x
      cycle : Q.Cycles .fst
      cycle = E.cycle
      abstract
        native : T.Chosen.read choice t ok .fst (Z.class x) ≡ Q.class cycle
        native = cong (λ h → h .fst (Z.class x)) S.read-computes ∙ E.computes
        evaluates : (y : Bar.In.B range t 1 .fst) →
          G.In.At.comparison range 1 t .fst .fst (cycle .fst) .fst y ≡
          binary .fst .fst (D.relative-evaluation (suc n) (Stage.projection J.F.obs) (A.v1 t ok .fst y) .fst (x .fst))
        evaluates = E.evaluates
