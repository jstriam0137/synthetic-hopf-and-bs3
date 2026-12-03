{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayOrderedAtomicClasses where

-- Every ordered word of binary generators represents the count basis
-- element with those multiplicities, not just the chosen ordered
-- representative used to construct the additive equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Bool.Properties using (isSetBool)
import Cubical.Data.Nat.Properties
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as DS
import HopfInvariantOne.Algebra.RectangularBarBlocks as Block
import HopfInvariantOne.Algebra.RectangularBidegreeIndices as Id
import HopfInvariantOne.Algebra.RectangularAtomicGrading as Grade
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as Sizes
import HopfInvariantOne.Algebra.MayAtomicTensorWords as Tensor
import HopfInvariantOne.Algebra.MayRectangularCochains as Cochain
import HopfInvariantOne.Algebra.MayRectangularDifferential as Diff
import HopfInvariantOne.Algebra.MayRectangularCohomology as Basis
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.MayBigradedBasis as GB
import HopfInvariantOne.Algebra.MayBigradedSlices as Slices
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.ExteriorBarDualCohomology as Full
import HopfInvariantOne.Algebra.ExteriorBarDual as Dual
import HopfInvariantOne.Algebra.ExteriorWordCounts as Count

import HopfInvariantOne.Algebra.MayAtomicClassCycles as Cycles

module Construction (d p q : ℕ) where
  open Cycles.Construction d p q public
  private
    rank = d · d
    k = suc p
    n = suc q
    module F = May.InDegree.Associated d

  numeric : Checked → Tri.Construction.Index d p q
  numeric (u , deg , wt) = Count.Construction.count rank n u , Count.Construction.count-degree rank n u ,
    (Grade.counts-word rank n (Grade.Construction.Graded.cost-index d d) u
      ∙ Sizes.At.cost-expand d n Sizes.internalCost u ∙ sym (Sizes.At.internal d n u) ∙ deg) ,
    (Grade.counts-word rank n (Grade.Construction.May.cost-index d d) u
      ∙ Sizes.At.cost-expand d n Sizes.mayCost u ∙ sym (Sizes.At.may d n u) ∙ wt)

  canonical : (a : Tri.Construction.Index d p q) → Checked
  canonical a = Count.Construction.representative rank n (a .fst , a .snd .fst) .fst ,
    (Grade.Construction.degree-count d d n (a .fst , a .snd .fst) ∙ a .snd .snd .fst) ,
    (Grade.Construction.weight-count d d n (a .fst , a .snd .fst) ∙ a .snd .snd .snd)

  on-canonical : (a : Tri.Construction.Index d p q)
    → Tri.Construction.equivalence d p q .fst .fst (Tri.Construction.Basis.basis d p q a .fst true) ≡ class (canonical a)
  on-canonical a = Tri.Construction.on-basis d p q a
    ∙ cong (F.Cohomology.class k q) (F.Cohomology.cycle≡ k q
      (cong (λ w → GB.Positive.monomial-class d p n (Id.Construction.encode d k n w))
        (Cubical.Data.Sigma.Σ≡Prop (λ w → isSetBool (Id.Construction.keep d k n w) true)
          {u = Basis.Construction.word d p q (Tri.Construction.to-words d p q a)} {v = index (canonical a)} refl)))

  on-ordered : (c : Checked) → Tri.Construction.equivalence d p q .fst .fst
      (Tri.Construction.Basis.basis d p q (numeric c) .fst true) ≡ class c
  on-ordered c = on-canonical (numeric c) ∙ same-count (canonical (numeric c)) c
    (Count.Construction.representative rank n (Count.Construction.countIndex rank n (c .fst)) .snd)
