{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SingleLoopSecondaryShift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.CanonicalTowerLoopShift as Loop
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as Abs
import HopfInvariantOne.Geometry.IteratedLoopShiftNaturality as N
import HopfInvariantOne.Geometry.RelativeLoopedProjectionSquare as Proj
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Page
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as LES
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.ExactCouple.FiniteWindowNaturality as Map

private
  absolute : (X : Pointed₀) (n : ℕ) → AbGroupHom (πAb n (Cubical.Homotopy.Loopspace.Ω X)) (πAb (suc n) X)
  absolute X n = GroupEquiv→GroupHom (Abs.iterated 1 n X)
module Row {X Y : Pointed₀} (f : X →∙ Y) (n : ℕ) where
  relative = GroupEquiv→GroupHom (Proj.At.relative 1 n f)
  Boundary = (x : πAb (suc n) (Cubical.Homotopy.Loopspace.Ω Y) .fst) →
    relative .fst (LES.Sequence.boundary (Ω→ f) n .fst x) ≡ LES.Sequence.boundary f (suc n) .fst (absolute Y (suc n) .fst x)

module Pair {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (n : ℕ) (bound : Row.Boundary f n) where
  private
    L = D.Duality.relative-first-differential (Ω→ f) (Ω→ g) n
    R = D.Duality.relative-first-differential f g (suc n)
  abstract
    square : (x : πAb (suc n) (fiber∙ (Ω→ g)) .fst) →
      Row.relative f n .fst (L .fst x) ≡ R .fst (Row.relative g (suc n) .fst x)
    square x = cong (Row.relative f n .fst) (LES.relative-first-as-boundary-projection (Ω→ f) (Ω→ g) n x)
      ∙ bound (πAbMap (suc n) (F.projection (Ω→ g)) .fst x)
      ∙ cong (LES.Sequence.boundary f (suc n) .fst) (sym (Proj.At.point 1 (suc n) g x))
      ∙ sym (LES.relative-first-as-boundary-projection f g (suc n) (Row.relative g (suc n) .fst x))

module At (t : TowerSix ℓ-zero) (n : ℕ) where
  private
    module T = TowerSix t
    module L = Page.Window (Loop.loop-tower 1 t) n using (window; source; target)
    module R = Page.Window t (suc n) using (window; source; target)
  module From (b₁ : Row.Boundary T.i₁ (2 + n)) (b₂ : Row.Boundary T.i₂ (suc n))
    (b₃ : Row.Boundary T.i₃ (suc n)) (b₄ : Row.Boundary T.i₄ n) where
    private
      src : H.ChainMap L.source R.source
      H.ChainMap.onIncoming src = Row.relative T.i₀ (3 + n)
      H.ChainMap.onMiddle src = Row.relative T.i₁ (2 + n)
      H.ChainMap.onOutgoing src = Row.relative T.i₂ (suc n)
      H.ChainMap.incoming-square src = Pair.square T.i₁ T.i₀ (2 + n) b₁
      H.ChainMap.outgoing-square src = Pair.square T.i₂ T.i₁ (suc n) b₂
      tgt : H.ChainMap L.target R.target
      H.ChainMap.onIncoming tgt = Row.relative T.i₂ (2 + n)
      H.ChainMap.onMiddle tgt = Row.relative T.i₃ (suc n)
      H.ChainMap.onOutgoing tgt = Row.relative T.i₄ n
      H.ChainMap.incoming-square tgt = Pair.square T.i₃ T.i₂ (suc n) b₃
      H.ChainMap.outgoing-square tgt = Pair.square T.i₄ T.i₃ n b₄
    window : Map.SecondaryWindowMap L.window R.window
    Map.SecondaryWindowMap.source-map window = src
    Map.SecondaryWindowMap.target-map window = tgt
    Map.SecondaryWindowMap.onB window = absolute T.X₂ (2 + n)
    Map.SecondaryWindowMap.onC window = absolute T.X₃ (2 + n)
    Map.SecondaryWindowMap.boundary-square window x = sym (Proj.At.point 1 (2 + n) T.i₁ x)
    Map.SecondaryWindowMap.step-square window x = sym (N.iterated-natural-point 1 (2 + n) T.i₂ x)
    Map.SecondaryWindowMap.layer-square window = b₃
    Map.SecondaryWindowMap.priorBoundary-square window x = sym (Proj.At.point 1 (2 + n) T.i₂ x)
    Map.SecondaryWindowMap.nextLayer-square window = b₂
    open Map.Induced window public using (sourceHomologyMap; targetHomologyMap; d2-naturality-hom)
