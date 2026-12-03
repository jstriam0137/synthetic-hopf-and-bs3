{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayAtomicClassCycles where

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
import HopfInvariantOne.Algebra.MilnorInternalGrading as Internal
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.RectangularMilnorWords as Words
import HopfInvariantOne.Algebra.MayRectangularCochains as Cochain
import HopfInvariantOne.Algebra.MayRectangularDifferential as Diff
import HopfInvariantOne.Algebra.MayBigradedBasis as GB
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.ExteriorBarDualCohomology as Full
import HopfInvariantOne.Algebra.ExteriorBarDual as Dual
import HopfInvariantOne.Algebra.ExteriorWordCounts as Count

module Construction (d p q : ℕ) where
  private
    rank = d · d
    k = suc p
    n = suc q
    tag = Id.tag d k
    full = Full.Construction.complex rank q
    block = Block.Construction.complex d d tag q
    target = May.InDegree.Associated.complex d k q

  Word = Dual.Construction.W.Word rank n
  Good : Word → Type₀
  Good u = (Internal.At.G.degree n (Words.Construction.At.encode d d n (Dual.Construction.W.factors rank n u)) ≡ d)
    × (Weight.Construction.weight n (Words.Construction.At.encode d d n (Dual.Construction.W.factors rank n u)) ≡ k)
  Checked = Σ[ u ∈ Word ] Good u
  index : Checked → Id.Construction.WordIndex d k n
  index (u , deg , wt) = Dual.Construction.W.factors rank n u , Id.tag-complete d k (Internal.At.G.degree n (Words.Construction.At.encode d d n (Dual.Construction.W.factors rank n u))) (Weight.Construction.weight n (Words.Construction.At.encode d d n (Dual.Construction.W.factors rank n u))) deg wt
  generator : Checked → GB.Positive.Index d p n
  generator c = Id.Construction.encode d k n (index c)
  cochain : Checked → May.InDegree.Associated.Gr d k n .fst
  cochain c = GB.Positive.monomial-class d p n (generator c)

  private
    raw : (u : Word) → Full.Construction.Homology.Cycles rank q .fst
    raw u = Dual.Construction.At.basis rank n (Dual.Construction.W.factors rank n u) .fst true , Dual.Construction.atomic-closed rank n u
    image : (u : Word) → HC.Construction.Cycles target .fst
    image u = HC.Induced.onCycles {source = block} {target = target} (Diff.Construction.chainMap d p q) (HC.Induced.onCycles {source = full} {target = block} (Block.Construction.project d d tag q) (raw u))

    image-on-word : (c : Checked) → image (c .fst) .fst ≡ cochain c
    image-on-word c = cong (Cochain.Construction.equivalence d p n .fst .fst)
      (kerGroup≡ (Block.Construction.Sub.discard d d tag n)
        (Id.Construction.Selected.All.select-included d k n (Id.Construction.keep d k n) (index c .fst) true (index c .snd)))
      ∙ Cochain.Construction.on-word d p n (index c)

  closed : (c : Checked) → May.InDegree.Associated.d d k n .fst (cochain c) ≡ AbGroupStr.0g (May.InDegree.Associated.Gr d k (suc n) .snd)
  closed c = cong (May.InDegree.Associated.d d k n .fst) (sym (image-on-word c)) ∙ image (c .fst) .snd
  class : Checked → May.InDegree.Associated.FirstPagePositive d k q .fst
  class c = May.InDegree.Associated.Cohomology.class d k q (cochain c , closed c)

  private
    class-image : (c : Checked) → HC.Induced.onHomology {source = block} {target = target} (Diff.Construction.chainMap d p q) (HC.Induced.onHomology {source = full} {target = block} (Block.Construction.project d d tag q) (Full.Construction.atomicClass rank q (c .fst))) ≡ class c
    class-image c = cong (May.InDegree.Associated.Cohomology.class d k q) (May.InDegree.Associated.Cohomology.cycle≡ d k q (image-on-word c))

  same-count : (c z : Checked) → Count.Construction.count rank n (c .fst) ≡ Count.Construction.count rank n (z .fst) → class c ≡ class z
  same-count c z same = sym (class-image c)
    ∙ cong (λ v → HC.Induced.onHomology {source = block} {target = target} (Diff.Construction.chainMap d p q) (HC.Induced.onHomology {source = full} {target = block} (Block.Construction.project d d tag q) v))
        (Full.Construction.At.same-count-class rank q (c .fst) (z .fst)
          (Cubical.Data.Sigma.Σ≡Prop (λ _ → Cubical.Data.Nat.Properties.isSetℕ _ _) {u = Count.Construction.countIndex rank n (c .fst)} {v = Count.Construction.countIndex rank n (z .fst)} same))
    ∙ class-image z

