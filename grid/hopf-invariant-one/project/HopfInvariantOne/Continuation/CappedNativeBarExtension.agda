{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CappedNativeBarExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Nat using (ℕ; suc; _+_; discreteℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤SumLeft; ≤SumRight; ≤-trans; suc-≤-suc)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.MilnorBigraded as N
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.FreeBarPositiveChainTest as Sep
import HopfInvariantOne.Geometry.GradedReducedOperationEvaluation as Tagged
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Operations
import HopfInvariantOne.Continuation.CappedNativeBarAxes as Axes
import HopfInvariantOne.Continuation.CappedNativeBarRow as CapRow
import HopfInvariantOne.Continuation.NativeBarWordOnTape as TapeWord
import HopfInvariantOne.Continuation.NativeRightBarCap as Cap
import HopfInvariantOne.Continuation.OrderedBarWordInduction as Ind
import HopfInvariantOne.Continuation.RightCapReindex as Weight
import HopfInvariantOne.Continuation.RightCapWordEvaluation as Value
open import HopfInvariantOne.Continuation.ProductWords as Typed using (Tape; cons; weight; join; addition)

module At (range : G.Cutoffs) (j : ℕ) (β : N.N j 1 .fst) (p k K w : ℕ)
  (split : k + j ≡ K) (small : w ≤ k) (large : w ≤ K) (X : Pointed₀) where
  private
    ar = p + 1
    module B = Bar.In range using (B; unit-leading; positive-leading; free-leading)
    module W = Typed.At range using (cell)
    module V = Word.At range p K w large X
    module S = Word.At range ar k w small X
    module T = Tagged.On X using (H; tag; extract; arguments)
    module C (i : ℕ) = Cap.At range i j β using (reduced; full)
    module R = CapRow.At range j β p k K w split small large X
  module From (v : V.Values) where
    private
      module M = R.From v
      module A = Axes.At.From range j β p k K w split small large X v
      ext = S.In.extension M.values
      module Test (d : ℕ) (b : d ≤ w) = Sep.At.Into range ar d (S.H d) (ext d b) (M.map d b)
      UnitEq : ℕ → Type₀
      UnitEq d = (b : d ≤ w) → Test.OnGenerators d b
      unit : ∀ d → UnitEq d
      unit = Weight.At.all j UnitEq high low
        where
        high : (i : ℕ) → UnitEq (i + j)
        high i b z = S.In.on-unit M.values d b z ∙ cong (λ m → m b .fst z) (M.values-above i)
          ∙ cong (subst T.H (R.shift i)) (sym (V.In.on-unit v i c cap-z)
            ∙ cong (V.In.extension v i c .fst) (λ t → cap-z , IsGroupHom.pres1 (C.reduced i (suc p) .snd) (~ t)))
          ∙ sym (cong (λ m → m b .fst (B.unit-leading d ar .fst z)) (M.map-above i))
          where
          d = i + j
          c = R.fits i b
          cap-z = C.reduced i p .fst z
        low : (d : ℕ) → Cubical.Relation.Nullary.¬ (j ≤ d) → UnitEq d
        low d out b z = S.In.on-unit M.values d b z ∙ cong (λ m → m b .fst z) (M.values-below d out)
          ∙ sym (cong (λ m → m b .fst (B.unit-leading d ar .fst z)) (M.map-below d out))
      module Positive (d : ℕ) (b : d ≤ w) where
        include = B.positive-leading d ar
        lhs = compGroupHom include (ext d b)
        rhs = compGroupHom include (M.map d b)
        module Head (a : ℕ) (θ : BasisWord (suc a)) (u : Tape p) (y : Tape 1)
          (q : weight (join (cons a θ u) y) ≡ d) where
          private
            e = suc a
            u′ = cons a θ u
            t = join u y
            z = join u′ y
            h = weight u
            c : weight t ≤ w
            c = ≤-trans (subst (weight t ≤_) q ≤SumRight) b
            c′ : h ≤ w
            c′ = ≤-trans (subst (h ≤_) (sym (addition u y)) ≤SumLeft) c
            b′ : weight u′ ≤ w
            b′ = ≤-trans (subst (weight u′ ≤_) (sym (addition u′ y) ∙ q) ≤SumLeft) b
            e-bounded : e ≤ w
            e-bounded = ≤-trans ≤SumLeft b′
            small-e : e < suc (k + weight t)
            small-e = suc-≤-suc (≤-trans e-bounded (≤-trans small ≤SumLeft))
            large-e : e < suc (K + h)
            large-e = suc-≤-suc (≤-trans e-bounded (≤-trans large ≤SumLeft))
            θ′ = Operations.At.Sum.basis e θ .fst true
            module New = TapeWord.At.From range ar k w small X M.values a θ t d q b c small-e
            module Old = TapeWord.At.From range p K w large X v a θ u (weight u′) refl b′ c′ large-e
            module Red = A.Red u y
            module Pos = A.Pos u′ y
            choice : Dec (weight y ≡ j) → lhs .fst (W.cell z q) ≡ rhs .fst (W.cell z q)
            choice (no out) = New.vanishes (Red.misses out (weight t) refl c) ∙ sym (Pos.misses out d q b)
            choice (yes ok) = T.extract (New.word
              ∙ T.arguments (Red.matched ok (weight t) refl c c′) e small-e large-e θ′
              ∙ sym (Old.scaled (Value.At.coefficient range h j β y))
              ∙ sym (Pos.matched ok d q b b′))
          on-word : lhs .fst (W.cell z q) ≡ rhs .fst (W.cell z q)
          on-word = choice (discreteℕ (weight y) j)
        whole : ∀ z → lhs .fst z ≡ rhs .fst z
        whole = Ind.At.Split.on-joined range (suc p) 1 d (S.H d) lhs rhs
          (λ { (cons a θ u) y q → Head.on-word a θ u y q })
    abstract
      agrees : (d : ℕ) (b : d ≤ w) (z : B.free-leading d ar .fst) →
        ext d b .fst z ≡ M.map d b .fst z
      agrees d b = Test.complete d b (unit d b) (λ q l → Positive.whole d b (Test.word d b q l))
