{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AtomicCutFamilies where

-- Build the literal list of target rectangle words for every cut, with
-- exact (d,w-1,h+1) proofs. Every binary Frobenius shift is retained.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Nat.Properties using (injSuc)
open import Cubical.Data.Nat.Order using (≤-reflexive)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.List.Base using (List)
import HopfInvariantOne.Algebra.ExteriorBarPrimitiveCochains as Atom
import HopfInvariantOne.Algebra.MayAtomicTensorWords as Tensor
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as Sizes
import HopfInvariantOne.Algebra.AtomicEdgeSplitting as Edge
import HopfInvariantOne.Algebra.AtomicEdgeGradings as Grades
import HopfInvariantOne.Algebra.CheckedWordSums as Sums
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.RectangularMilnorWords as Words

module InDegree (d : ℕ) where
  private rank = d · d

  Checked : (weight arity : ℕ) → Type₀
  Checked k n = Σ[ u ∈ Atom.Construction.Word rank n ] (Sizes.At.degree d n u ≡ d) × (Sizes.At.weight d n u ≡ k)
  raw : (k n : ℕ) → Checked k n → Full.C n .fst
  raw k n u = Filtration.Construction.P.monomial-value n (Words.Construction.At.encode d d n (Atom.Construction.factors rank n (u .fst)))

  module From (k n : ℕ) (u : Checked (suc k) n) where
    private
      word = Tensor.Rectangle.expand d d n (u .fst)
      m = suc n
    Target = Checked k m

    internal : (z : Tensor.Word m) → Grades.Grade n word z → Sizes.sumWord m Sizes.internalCost z ≡ d
    internal z h = h .fst ∙ sym (Sizes.At.internal d n (u .fst)) ∙ u .snd .fst
    weight : (z : Tensor.Word m) → Grades.Grade n word z → Sizes.sumWord m Sizes.mayCost z ≡ k
    weight z h = injSuc (h .snd ∙ sym (Sizes.At.may d n (u .fst)) ∙ u .snd .snd)

    atom-word : (z : Tensor.Word m) → Grades.Grade n word z → Atom.Construction.Word rank m
    atom-word z h = Grades.Fit.embed d m z (≤-reflexive (internal z h))
    expands : (z : Tensor.Word m) (h : Grades.Grade n word z) → Tensor.Rectangle.expand d d m (atom-word z h) ≡ z
    expands z h = Grades.Fit.expand d m z (≤-reflexive (internal z h))

    target : (z : Tensor.Word m) → Grades.Grade n word z → Target
    target z h = atom-word z h ,
      (Sizes.At.internal d m (atom-word z h) ∙ cong (Sizes.sumWord m Sizes.internalCost) (expands z h) ∙ internal z h) ,
      (Sizes.At.may d m (atom-word z h) ∙ cong (Sizes.sumWord m Sizes.mayCost) (expands z h) ∙ weight z h)

    terms : List Target
    terms = Sums.Checked.list (Grades.Grade n word) target (Grades.cut-grades n word)

    on-target : (z : Tensor.Word m) (h : Grades.Grade n word z)
      → raw k m (target z h) ≡ Tensor.poly m z
    on-target z h = Tensor.Rectangle.polynomial d d m (atom-word z h) ∙ cong (Tensor.poly m) (expands z h)

    boundary : Full.d n .fst (raw (suc k) n u) ≡ Edge.total (Full.A m) (raw k m) terms
    boundary = cong (Full.d n .fst) (Tensor.Rectangle.polynomial d d n (u .fst)) ∙ Edge.boundary n word
      ∙ Sums.Checked.sum-matching (Grades.Grade n word) target (Full.A m) (Tensor.poly m) (raw k m) (λ z h → sym (on-target z h)) (Grades.cut-grades n word)
