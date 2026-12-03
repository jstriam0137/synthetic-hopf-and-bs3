{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.PrimitiveGeometricCycleRepresentative where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isInKer; IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import HopfInvariantOne.Geometry.RelativeOperationDual as R
import HopfInvariantOne.Geometry.IntrinsicAdamsSecondPage as Intrinsic
import HopfInvariantOne.Geometry.GeometricSyzygyDual as Syzygy
import HopfInvariantOne.Geometry.OperationDualDifferential as Op
import HopfInvariantOne.Geometry.FiniteLayerEvaluationDuality as Fin
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Dual

module At {X : Pointed₀} {F M E : EMCoordinates} (a : Observations X F) (b : Observations (Stage.next a) M) (c : Observations (Stage.next b) E) (n : ℕ) where
  private
    f = Stage.projection c
    g = Stage.projection b
    h = Stage.projection a
    module A = R.At b (suc n) using (module G; equivalence; evaluating)
    module B = R.At c n using (module G; equivalence; evaluating)
    module D = Dual.Duality f g using (relative-first-differential)
    module V = Fin.StageAgreement b using (evaluation-agrees)
    module C = Intrinsic.Pair b c n using (chain-square)
    module Z = Op.Step f g (3 + n) using (precompose)
  module S = Syzygy.At f g h (3 + n) using (Forms; cycle; δ)
  module From (middle : A.G.Complete) (next : B.G.Complete) (v : S.Forms .fst) where
    private
      m = S.cycle .fst v
      e = A.equivalence middle
      q = B.equivalence next
    representative : πAb (suc n) (fiber∙ g) .fst
    representative = invEq (e .fst) (m .fst)
    private
      value : A.evaluating .fst representative ≡ m .fst
      value = secEq (e .fst) (m .fst)
    is-cycle : isInKer (D.relative-first-differential n) representative
    is-cycle = sym (retEq (q .fst) _) ∙ cong (invEq (q .fst))
      (C.chain-square representative ∙ cong (Z.precompose .fst) value ∙ m .snd ∙ sym (IsGroupHom.pres1 (q .snd))) ∙ retEq (q .fst) _
    reads : (u : coHomRed (4 + n) ℤ/2 (PointedArrow.Cofiber g)) → Dual.relative-evaluation (suc n) g u .fst representative ≡ v .fst .fst (S.δ .fst u)
    reads u = V.evaluation-agrees (suc n) u representative ∙ cong (λ x → x .fst .fst u) value
