{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.RightCapAugmentation where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ; suc; _+_; znots)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.ExteriorCoefficientTensor as Bit
import HopfInvariantOne.Algebra.MilnorBigraded as N
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.GradedActualBarCup as X
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.OrderedWordTensorEvaluation as E
import HopfInvariantOne.Continuation.NativeRightBarCap as Cap
import HopfInvariantOne.Continuation.OrderedBarWordInduction as Ind
import HopfInvariantOne.Continuation.ProductWordCoverage as Basis
import HopfInvariantOne.Continuation.RightCapWordEvaluation as Value
open import HopfInvariantOne.Continuation.ProductWords as Typed using (Tape; nil; weight)

module At (range : G.Cutoffs) (j : ℕ) (β : N.N j 1 .fst) where
  private
    module B = Bar.In range using (B)
    module W = Typed.At range using (index; cell)
    module Xr = X.In.At range using (I; axis; evaluates)
    χ = G.In.At.comparison range 1 j .fst .fst β
    T = B.B 0 0
    module V (i : ℕ) = Value.At range i j β using (coefficient; module Pair)
    cap : ∀ i → AbGroupHom (B.B (i + j) 1) (B.B i 0)
    cap i = Cap.At.reduced range i j β 0
  empty : AbGroupHom Scalars T
  empty = G.In.At.Sum.basis range 0 0 (W.index nil refl .fst)
  private
    scales : ∀ b → Bit.Scalar.scale T b (W.cell nil refl) ≡ empty .fst b
    scales false = sym (IsGroupHom.pres1 (empty .snd))
    scales true = refl
  abstract
    at-right-weight : (z : B.B j 1 .fst) → cap 0 .fst z ≡ empty .fst (χ .fst z)
    at-right-weight = Ind.At.Into.on-tapes range 1 j T (cap 0) (compGroupHom χ empty) λ u t →
      V.Pair.selected 0 nil u t refl ∙ scales (V.coefficient 0 u)
      ∙ cong (empty .fst) (sym (Xr.evaluates 1 j (W.index u t) β
          ∙ cong (λ w → E.read 1 w .fst (β .fst .fst)) (Basis.At.actual-tape range u t)))
    above-right-weight : (l : ℕ) (z : B.B (suc l + j) 1 .fst) → cap (suc l) .fst z ≡ AbGroupStr.0g (B.B (suc l) 0 .snd)
    above-right-weight l = Ind.At.Into.on-tapes range 1 (suc l + j) (B.B (suc l) 0) (cap (suc l)) trivGroupHom
      (λ u t → V.Pair.misses (suc l) nil u t znots)
