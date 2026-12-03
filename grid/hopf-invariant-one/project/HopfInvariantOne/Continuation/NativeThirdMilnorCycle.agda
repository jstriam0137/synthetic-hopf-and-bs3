{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeThirdMilnorCycle where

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
import HopfInvariantOne.Geometry.FiniteThirdShiftedWindow as Third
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
    module L₂ = C.Row (tower .snd .snd .fst)
    module L₃ = C.Row (tower .snd .snd .snd .fst)
    module L₄ = C.Row (tower .snd .snd .snd .snd .fst)
    module I = Coverage.Window.Single u w room (tower .snd .snd .fst)
    module J = Coverage.Window.Single u w room (tower .snd .snd .snd .fst)
    module K = Coverage.Window.Single u w room (tower .snd .snd .snd .snd .fst)
    module T = Third.At b w room range tower
    module V = Rows.Window.On b w room range tower
  module From (choice : V.Comparison.Comparison) (t : ℕ) (ok : t ≤ w) where
    private
      n = u + t
      module A = V.Chosen choice
      module Z = H.Construction (Actual.At.source I.F.obs J.F.obs K.F.obs n)
      module Q = N.Cohomology t 2
      module S = Reader.Window.Triple.From.In u w room range 0 (tower .snd .snd) 2
        A.v2 A.v3 A.v4 A.law2 A.law3 t ok
      module R = Read.At.From I.F.obs J.F.obs K.F.obs range 2 u w L₂.ample L₃.ample L₄.ample t ok
        (I.complete (2 + n) t ok refl) (J.complete (suc n) t ok refl) (K.complete n t ok refl) A.v2 A.v3 A.v4
      raw = S.read
    module On (x : Z.Cycles .fst) where
      private module E = R.Laws (A.law2 t ok) (A.law3 t ok) x
      cycle : Q.Cycles .fst
      cycle = E.cycle
      abstract
        native : T.From.read choice t ok .fst (Z.class x) ≡ Q.class cycle
        native = cong (λ q → subst (λ Y → AbGroupHom Y (N.CohomologyPositive t 2)) q raw .fst (Z.class x))
            (T.page-computes t)
          ∙ cong (λ h → h .fst (Z.class x)) (substRefl {B = λ Y → AbGroupHom Y (N.CohomologyPositive t 2)} raw
            ∙ S.read-computes)
          ∙ E.computes
        evaluates : (y : Bar.In.B range t 3 .fst) →
          G.In.At.comparison range 3 t .fst .fst (cycle .fst) .fst y ≡
          binary .fst .fst (D.relative-evaluation (suc n) (Stage.projection J.F.obs) (A.v3 t ok .fst y) .fst (x .fst))
        evaluates = E.evaluates
