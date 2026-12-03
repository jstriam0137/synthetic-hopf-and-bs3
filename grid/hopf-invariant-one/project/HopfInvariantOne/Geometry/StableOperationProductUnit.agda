{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableOperationProductUnit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableUniversalOperationEvaluation as Universal
import HopfInvariantOne.Geometry.GradedReducedOperationEvaluation as Eval
import HopfInvariantOne.Geometry.StableReducedOperationUnit as Unit
import HopfInvariantOne.Geometry.GradedOperationMultiplication as Product

private
  module Coordinate (X : Pointed₀) (k : ℕ) (b : 0 < suc k) where
    private
      module T = Eval.On X using (tag; apply; cast; H)
      H : ℕ → Type₀
      H m = coHomRed m ℤ/2 X
      p = +-zero k
    unit : (x : H (suc k)) → T.apply k 0 b Unit.unit x ≡ T.tag k x
    unit x = T.cast p u ∙ cong (T.tag k) (cong (λ h → subst H h u) (isSetℕ _ _ (cong suc p) (+-zero (suc k))) ∙ Unit.At.acts k b X x)
      where u = Act.At.On.action k 0 b Unit.unit X .fst x

module At (d : ℕ) (a : Op.Operations d .fst) where
  private
    inside : d < suc d
    inside = ≤-refl
    p = +-zero d
    outer-range : d + 0 < suc d
    outer-range = subst (_< suc d) (sym p) inside
    module L = Product.At.Window d 0 d outer-range using (small; next)
    module R = Product.At.Window 0 d d inside using (small; next)
    module U = Universal.At d d inside using (K; universal; faithful)
    module T = Eval.On U.K using (extract; apply; coefficients; composite; arguments; operation)
    v = T.apply d d inside a U.universal
  abstract
    outer : subst (λ e → Op.Operations e .fst) p (Op.At.compose d 0 Unit.unit a) ≡ a
    outer = U.faithful _ _ (T.extract
      (sym (T.coefficients p d outer-range inside (Op.At.compose d 0 Unit.unit a) U.universal)
      ∙ sym (T.composite d d 0 outer-range inside L.next a Unit.unit U.universal)
      ∙ Coordinate.unit U.K (d + d) L.next (v .snd)))
    inner : Op.At.compose 0 d a Unit.unit ≡ a
    inner = U.faithful _ _ (T.extract (sym (T.composite d 0 d inside R.small R.next Unit.unit a U.universal)
      ∙ T.arguments (Coordinate.unit U.K d R.small U.universal) d R.next inside a))
