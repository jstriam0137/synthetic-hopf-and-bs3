{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductWholeComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; _and_)
open import Cubical.Data.Nat using (ℕ; suc; _+_; inj-m+; discreteℕ)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct using (_⊗_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorBigraded as Milnor
import HopfInvariantOne.Algebra.MilnorBigradedMultiplication as Cup
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Words
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FreeBarCupEvaluation as Evaluation
import HopfInvariantOne.Geometry.GradedActualBarCup as X
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.OrderedWordTensorEvaluation as E
import HopfInvariantOne.Geometry.OperationWordProductSplit as Ordered
import HopfInvariantOne.Continuation.ProductPolynomialWeight as Weight
import HopfInvariantOne.Continuation.ProductWangReadout as Readout
import HopfInvariantOne.Continuation.ProductWordCoverage as Basis
import HopfInvariantOne.Continuation.ProductWordDiagonal as Diagonal
open import HopfInvariantOne.Continuation.ProductWords as Typed
  using (Tape; weight; join; addition; profile)

module At (range : G.Cutoffs) where
  private
    module B = Bar.In range using (B; free-leading)
    module W = Typed.At range using (index; cell)
    module Xr = X.In.At range using (I; axis; tape; evaluates)
    module C = Diagonal.At range using (cut; reduced; matches; misses)
    module R = Basis.At range using (words; actual-tape)
    test = G.In.At.comparison range
    reads : ∀ {p i} (u : Tape p) (e : weight u ≡ i) (α : Milnor.N i p .fst) →
      test p i .fst .fst α .fst (W.cell u e) ≡ E.read p (Basis.word u) .fst (α .fst .fst)
    reads {p} {i} u e α = Xr.evaluates p i (W.index u e) α
      ∙ cong (λ z → E.read p z .fst (α .fst .fst)) (R.actual-tape u e)

    module Joined {p q} (u : Tape p) (v : Tape q) where
      private
        Sum : ℕ → ℕ → Type₀
        Sum i j = weight (join u v) ≡ i + j
        Statement : (i j : ℕ) → weight u ≡ i → weight v ≡ j → Type₀
        Statement i j l r = (total : Sum i j) →
          C.reduced p q i j .fst (W.cell (join u v) total)
          ≡ _⊗_ {AGr = B.B i p} {BGr = B.B j q} (W.cell u l) (W.cell v r)
      selected : {i j : ℕ} (l : weight u ≡ i) (r : weight v ≡ j) → Statement i j l r
      selected l r = J (λ i l → {j : ℕ} (r : weight v ≡ j) → Statement i j l r)
        (J (λ j r → Statement (weight u) j refl r) (C.matches u v)) l r

  module Compare (p q i j : ℕ) (α : Milnor.N i (suc p) .fst) (β : Milnor.N j q .fst) where
    private
      n = suc p + q
      d = i + j
      M = Cup.product i j (suc p) q α β
      module Coeff = X.In.Pair range (suc p) q i j using (coefficient; multiplicative)
      coefficient = Coeff.coefficient (M .fst .fst)
      source = compGroupHom (C.reduced (suc p) q i j) coefficient
      target = test n d .fst .fst M
      module Raw = Readout.At.Diagonal range i j (suc p) q (C.cut (suc p) q) α β

    module Pair (u : Tape (suc p)) (v : Tape q) (total : weight (join u v) ≡ d) where
      private
        x = W.cell (join u v) total
        left = E.read (suc p) (Basis.word u) .fst (α .fst .fst)
        right = E.read q (Basis.word v) .fst (β .fst .fst)
        polynomial : target .fst x ≡ (left and right)
        polynomial = reads (join u v) total M
          ∙ Ordered.split p q (Basis.word (join u v)) (α .fst .fst) (β .fst .fst)
          ∙ cong₂ _and_
             (cong (λ w → E.read (suc p) w .fst (α .fst .fst)) (Basis.prefix-tape u v))
             (cong (λ w → E.read q w .fst (β .fst .fst)) (Basis.suffix-tape u v))
        zeros : ¬ (weight u ≡ i) → source .fst x ≡ target .fst x
        zeros ne = cong (coefficient .fst) (C.misses u v i j total ne) ∙ IsGroupHom.pres1 (coefficient .snd)
          ∙ sym (polynomial ∙ cong (_and right) (Weight.At.vanishes (suc p) i (profile u) (Basis.operations u) ne α))
        positive : (l : weight u ≡ i) → source .fst x ≡ target .fst x
        positive l = cong (coefficient .fst) (Joined.selected u v l r total)
          ∙ cong (λ f → f .fst (W.cell u l ⊗ W.cell v r)) (Coeff.multiplicative α β)
          ∙ cong₂ _and_ (reads u l α) (reads v r β) ∙ sym polynomial
          where
          r : weight v ≡ j
          r = inj-m+ {m = i} (cong (_+ weight v) (sym l) ∙ sym (addition u v) ∙ total)
        cases : Dec (weight u ≡ i) → source .fst x ≡ target .fst x
        cases (yes l) = positive l
        cases (no ne) = zeros ne
      agrees : source .fst x ≡ target .fst x
      agrees = cases (discreteℕ (weight u) i)

    private
      on-tape : (w : Tape n) (eq : weight w ≡ d) → source .fst (W.cell w eq) ≡ target .fst (W.cell w eq)
      on-tape w = J (λ z _ → (eq : weight z ≡ d) → source .fst (W.cell z eq) ≡ target .fst (W.cell z eq))
        (Pair.agrees u v) (parts .snd .snd)
        where
        parts = Basis.split (suc p) q w
        u = parts .fst
        v = parts .snd .fst
      on-axis : (x : Xr.I n d) → source .fst (Xr.axis n d x) ≡ target .fst (Xr.axis n d x)
      on-axis x = subst (λ y → source .fst (Xr.axis n d y) ≡ target .fst (Xr.axis n d y))
        (cover .snd .snd) (on-tape (cover .fst) (cover .snd .fst))
        where cover = R.words n d x

    comparison : source ≡ target
    comparison = Words.Total.Into.separates range n d Scalars source target (λ prof w → on-axis (prof , w))

    agrees : (z : B.free-leading d n .fst) → Raw.read z ≡ Evaluation.In.Term.E.chart range n d .fst .fst M .fst .fst z
    agrees z = Raw.factors z ∙ cong (λ f → f .fst (z .fst)) comparison ∙ sym (Evaluation.In.Term.evaluate range n d M z)
