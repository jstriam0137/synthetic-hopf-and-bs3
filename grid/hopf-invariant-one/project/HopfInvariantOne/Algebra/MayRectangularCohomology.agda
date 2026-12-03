{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayRectangularCohomology where

-- Additive basis of the genuine normalized May E₁ page in every exact
-- internal degree, positive May weight and positive cohomological
-- degree. Basis vectors have explicit ordered binary monomial cycles.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as DS
import HopfInvariantOne.Algebra.RectangularBarBlocks as Block
import HopfInvariantOne.Algebra.RectangularBarCohomology as Bar
import HopfInvariantOne.Algebra.RectangularBidegreeIndices as Id
import HopfInvariantOne.Algebra.MayRectangularCochains as C
import HopfInvariantOne.Algebra.MayRectangularDifferential as D
import HopfInvariantOne.Algebra.MayBigradedBasis as Basis
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.ExteriorBarDual as Dual
import HopfInvariantOne.Algebra.ExteriorBarDualCohomology as Transfer

module Construction (d p q : ℕ) where
  private
    w = suc p
    n = suc q
    tag = Id.tag d w
    size = d · d
    source = Block.Construction.complex d d tag q
    target = May.InDegree.Associated.complex d w q
    f = D.Construction.chainMap d p q
    eq = C.Construction.equivalence d p
    module Map = HC.Induced {source = source} {target = target} f
    module Pr = HC.Induced {source = Transfer.Construction.complex size q} {target = source}
      (Block.Construction.project d d tag q)
    injective : isInjective (HC.ChainMap.onOutgoing f)
    injective = isMono→isInjective (GroupEquiv→GroupHom (eq (suc n))) λ {x} {y} e →
      sym (retEq (eq (suc n) .fst) x) ∙ cong (invEq (eq (suc n) .fst)) e ∙ retEq (eq (suc n) .fst) y
    module T = Transfer.Transfer {S = source} {T = target} f (eq n .fst .snd)
      (isEquiv→isSurjection (eq q .fst .snd)) injective

  CountIndex = Bar.Construction.CountIndex d d tag q
  chosen = Bar.Construction.chosen d d tag q
  Index = Σ[ a ∈ CountIndex ] chosen a ≡ true
  CountBasis = Bar.Construction.CountBasis d d tag q

  equivalence : AbGroupEquiv CountBasis (May.InDegree.Associated.FirstPagePositive d w q)
  equivalence = compGroupEquiv (Bar.Construction.equivalence d d tag q) T.equivalence

  word : Index → Id.Construction.WordIndex d w n
  word a = Bar.Construction.word d d tag q (a .fst) , a .snd

  representative : Index → May.InDegree.Associated.Gr d w n .fst
  representative a = Basis.Positive.monomial-class d p n (Id.Construction.encode d w n (word a))

  private
    rawCycle : (a : Index) → Transfer.Construction.Homology.Cycles size q .fst
    rawCycle a = Dual.Construction.At.basis size n (word a .fst) .fst true ,
      Dual.Construction.atomic-closed size n (Bar.Construction.representative d d tag q (a .fst))
    image : Index → HC.Construction.Cycles target .fst
    image a = Map.onCycles (Pr.onCycles (rawCycle a))

    image-word : (a : Index) → image a .fst ≡ representative a
    image-word a = cong (eq n .fst .fst) (kerGroup≡ (Block.Construction.Sub.discard d d tag n)
        (Id.Construction.Selected.All.select-included d w n (Id.Construction.keep d w n) (word a .fst) true (a .snd)))
      ∙ C.Construction.on-word d p n (word a)

  closed : (a : Index) → May.InDegree.Associated.d d w n .fst (representative a)
    ≡ AbGroupStr.0g (May.InDegree.Associated.Gr d w (suc n) .snd)
  closed a = cong (May.InDegree.Associated.d d w n .fst) (sym (image-word a)) ∙ image a .snd

  on-basis : (a : Index) → equivalence .fst .fst (DS.Construction.basis Index (λ _ → AC.Scalars) a .fst true)
    ≡ May.InDegree.Associated.Cohomology.class d w q (representative a , closed a)
  on-basis a = cong (T.equivalence .fst .fst) (Bar.Construction.on-generator d d tag q a
      ∙ Block.Construction.Homology.project-class d d tag q (rawCycle a))
    ∙ T.on-class (Pr.onCycles (rawCycle a))
    ∙ cong (May.InDegree.Associated.Cohomology.class d w q) (May.InDegree.Associated.Cohomology.cycle≡ d w q (image-word a))
