{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.RightCapWordEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Bool using (Bool; false; true; _and_; and-identityʳ; and-zeroʳ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.ExteriorCoefficientTensor as Bit
import HopfInvariantOne.Algebra.MilnorBigraded as N
import HopfInvariantOne.Algebra.MilnorConcatenation as Cat
import HopfInvariantOne.Algebra.MilnorBigradedMultiplication as Cup
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ActualOperationBarDuality as Dual
import HopfInvariantOne.Geometry.GradedActualBarCup as X
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.OperationWordProductSplit as Ordered
import HopfInvariantOne.Geometry.OrderedWordTensorEvaluation as E
import HopfInvariantOne.Continuation.EmptyPrefixProduct as EmptyCut
import HopfInvariantOne.Continuation.NativeRightBarCap as Cap
import HopfInvariantOne.Continuation.ProductPolynomialWeight as Weight
import HopfInvariantOne.Continuation.ProductWordCoverage as Basis
open import HopfInvariantOne.Continuation.ProductWords as Typed
  using (Tape; nil; cons; weight; join; profile)

private
  scaled : (b a : Bool) → (a and b) ≡ Bit.Scalar.scale Scalars b a
  scaled false a = and-zeroʳ a
  scaled true a = and-identityʳ a
  split : (p : ℕ) (u : Tape p) (v : Tape 1) → ∀ x y →
    E.read (p + 1) (Basis.word (join u v)) .fst
      (Cat.concatenate p 1 x y)
    ≡ E.read p (Basis.word u) .fst x and E.read 1 (Basis.word v) .fst y
  split zero nil v = EmptyCut.At.split 1 (Basis.word nil) (Basis.word v)
  split (suc p) u v x y = Ordered.split p 1 (Basis.word (join u v)) x y
    ∙ cong₂ _and_
      (cong (λ tape → E.read (suc p) tape .fst x) (Basis.prefix-tape u v))
      (cong (λ tape → E.read 1 tape .fst y) (Basis.suffix-tape u v))

module At (range : G.Cutoffs) (i j : ℕ) (β : N.N j 1 .fst) where
  private
    module W = Typed.At range using (index; cell)
    module C = Cap.At range i j β using (reduced; paired)
    module B = Bar.In range i using (B)
    chart = G.In.At.comparison range
    reads : ∀ {p l} (u : Tape p) (e : weight u ≡ l) (α : N.N l p .fst) →
      chart p l .fst .fst α .fst (W.cell u e) ≡ E.read p (Basis.word u) .fst (α .fst .fst)
    reads {p} {l} u e α = X.In.At.evaluates range p l (W.index u e) α
      ∙ cong (λ z → E.read p z .fst (α .fst .fst)) (Basis.At.actual-tape range u e)
  coefficient : Tape 1 → Bool
  coefficient v = E.read 1 (Basis.word v) .fst (β .fst .fst)
  module Pair {p : ℕ} (u : Tape p) (v : Tape 1) (total : weight (join u v) ≡ i + j) where
    private
      x = W.cell (join u v) total
      evaluate : (α : N.N i p .fst) → chart p i .fst .fst α .fst (C.reduced p .fst x)
        ≡ E.read p (Basis.word u) .fst (α .fst .fst) and coefficient v
      evaluate α = C.paired p α x ∙ reads (join u v) total (Cup.product i j p 1 α β)
        ∙ split p u v (α .fst .fst) (β .fst .fst)
      test : (y : B.B p .fst) →
        ((α : N.N i p .fst) → chart p i .fst .fst α .fst (C.reduced p .fst x)
          ≡ chart p i .fst .fst α .fst y) → C.reduced p .fst x ≡ y
      test y h = Dual.Points.separates range p i (C.reduced p .fst x) y λ f →
        let eq = secEq (chart p i .fst) f
        in cong (λ g → g .fst (C.reduced p .fst x)) (sym eq)
          ∙ h (invEq (chart p i .fst) f) ∙ cong (λ g → g .fst y) eq
    abstract
      selected : (l : weight u ≡ i) → C.reduced p .fst x ≡ Bit.Scalar.scale (B.B p) (coefficient v) (W.cell u l)
      selected l = test _ λ α → evaluate α ∙ scaled (coefficient v) _
        ∙ cong (Bit.Scalar.scale Scalars (coefficient v)) (sym (reads u l α))
        ∙ sym (Bit.scalar-natural (chart p i .fst .fst α) (coefficient v) (W.cell u l))
      misses : ¬ (weight u ≡ i) → C.reduced p .fst x ≡ AbGroupStr.0g (B.B p .snd)
      misses ne = test _ λ α → evaluate α
        ∙ cong (_and coefficient v) (Weight.At.vanishes p i (profile u) (Basis.operations u) ne α)
        ∙ sym (IsGroupHom.pres1 (chart p i .fst .fst α .snd))
