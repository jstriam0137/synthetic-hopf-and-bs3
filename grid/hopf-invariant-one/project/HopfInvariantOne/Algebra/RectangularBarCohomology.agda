{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularBarCohomology where

-- Compute the actual cohomology of each selected internal-degree/May-
-- weight block of the normalized exterior bar dual. A count basis
-- element is represented by the literal ordered word of primitive
-- generators, projected into the chosen subgroup.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as DS
import HopfInvariantOne.Algebra.RectangularBarBlocks as Blocks
import HopfInvariantOne.Algebra.RectangularBarSupport as Support
import HopfInvariantOne.Algebra.ExteriorBarDual as Dual
import HopfInvariantOne.Algebra.ExteriorBarBasis as Count
import HopfInvariantOne.Algebra.ExteriorBarDualCohomology as Full
import HopfInvariantOne.Algebra.SelectedCohomologyBasis as Split

module Construction (g b : ℕ) (tag : ℕ → ℕ → Bool) (q : ℕ) where
  private
    size = g · b
    k = suc q
    Word = Support.Construction.Word g b k
    keep = Support.Construction.Selection.keep g b tag k
    module WD = DS.Construction Word (λ _ → AC.Scalars)

  CountIndex : Type₀
  CountIndex = Count.Construction.V.Index size k

  representative : CountIndex → Dual.Construction.W.Word size k
  representative a = Count.Construction.V.representative size k a .fst

  word : CountIndex → Word
  word a = Dual.Construction.W.factors size k (representative a)

  chosen : CountIndex → Bool
  chosen a = keep (word a)

  CountBasis : AbGroup ℓ-zero
  CountBasis = DS.Construction.Total (Σ[ a ∈ CountIndex ] chosen a ≡ true) (λ _ → AC.Scalars)

  Cohomology : AbGroup ℓ-zero
  Cohomology = HC.Construction.Homology (Blocks.Construction.complex g b tag q)

  private
    include = Blocks.Construction.Homology.inclusion g b tag q
    project = Blocks.Construction.Homology.projection g b tag q
    E = Full.Construction.At.equivalence size q
    basis = Count.Construction.At.basis size q

    atomic : CountIndex → Full.Construction.Homology.Cycles size q .fst
    atomic a = Dual.Construction.At.basis size k (word a) .fst true ,
      Dual.Construction.atomic-closed size k (representative a)

    selected : (a : CountIndex) → chosen a ≡ true
      → include .fst (project .fst (E .fst .fst (basis a .fst true))) ≡ E .fst .fst (basis a .fst true)
    selected a keep-a = cong (λ z → include .fst (project .fst z)) (Full.Construction.At.on-basis size q a)
      ∙ Blocks.Construction.Homology.select-class g b tag q (atomic a)
      ∙ cong (Full.Construction.Homology.class size q) (Full.Construction.Homology.cycle≡ size q (WD.select-included keep (word a) true keep-a))
      ∙ sym (Full.Construction.At.on-basis size q a)

    excluded : (a : CountIndex) → chosen a ≡ false
      → include .fst (project .fst (E .fst .fst (basis a .fst true)))
        ≡ AbGroupStr.0g (Full.Construction.Cohomology size q .snd)
    excluded a drop-a = cong (λ z → include .fst (project .fst z)) (Full.Construction.At.on-basis size q a)
      ∙ Blocks.Construction.Homology.select-class g b tag q (atomic a)
      ∙ cong (Full.Construction.Homology.class size q)
        (Full.Construction.Homology.cycle≡ size q {y = AbGroupStr.0g (Full.Construction.Homology.Cycles size q .snd)}
          (WD.select-excluded keep (word a) true drop-a))
      ∙ IsGroupHom.pres1 (Full.Construction.Homology.classHom size q .snd)

    module Calculation = Split.Construction.Comparison CountIndex chosen (Full.Construction.Cohomology size q) Cohomology
      include project (Blocks.Construction.Homology.retract-class g b tag q) E selected excluded

  equivalence : AbGroupEquiv CountBasis Cohomology
  equivalence = Calculation.equivalence

  on-generator : (a : Σ[ z ∈ CountIndex ] chosen z ≡ true)
    → equivalence .fst .fst (DS.Construction.basis (Σ[ z ∈ CountIndex ] chosen z ≡ true) (λ _ → AC.Scalars) a .fst true)
      ≡ project .fst (Full.Construction.atomicClass size q (representative (a .fst)))
  on-generator a = Calculation.on-generator a ∙ cong (project .fst) (Full.Construction.At.on-basis size q (a .fst))
