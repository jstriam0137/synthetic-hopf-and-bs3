{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangMinimalMayPage where

-- The actual weight-three, cohomological-degree-three May E₁ group
-- at 1 + 2^(j+1), with its canonical generator h₀ hⱼ².
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order using (≤-reflexive)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
import HopfInvariantOne.Algebra.WangMinimalMayWords as Words
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.AtomicEdgeGradings as Grades
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as Ordered
import HopfInvariantOne.Algebra.TripleEndpointCounts as Counts
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.SparseThirdFourthTable as Table
import HopfInvariantOne.Algebra.ExteriorWordCounts as C
import HopfInvariantOne.Algebra.DirectSumEmptyPoint as Support
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MayBigraded as May

module InDegree (d j : ℕ) (fits-degree : d ≡ Words.degree j) where
  private
    module I = Tri.Construction d 2 2
    module O = Ordered.Construction d 2 2
    module F = Grades.Fit d
    module Count = Counts.Construction d
    module B = W.Rectangle d d
    triple : {A : Type₀} {X : Type₀} → Σ A (λ _ → Σ A (λ _ → Σ A (λ _ → X))) → R.Triple A
    triple (x , y , z , _) = x , y , z
    candidate = Words.standard j
    original = Words.word candidate
    deg = Words.standard-degree j ∙ sym fits-degree
    local = F.embed 3 original (≤-reflexive deg)
    expands = F.expand 3 original (≤-reflexive deg)

  target-word : O.Checked
  target-word = local ,
    (S.At.internal d 3 local ∙ cong (S.sumWord 3 S.internalCost) expands ∙ deg) ,
    (S.At.may d 3 local ∙ cong (S.sumWord 3 S.mayCost) expands)

  private
    bases : (i : I.Index) → let c = O.canonical i in
      Σ[ o ∈ R.Order ] Table.map₃ Count.edge (triple (c .fst)) ≡ R.order o (Table.map₃ Table.endpoint candidate)
    bases i = o , cong (Table.map₃ Table.endpoint) eq ∙ Table.map-order Table.endpoint o candidate
      where
      c = O.canonical i
      edgeword = Table.map₃ B.coordinates (triple (c .fst))
      result = Words.classify j edgeword (sym (S.At.internal d 3 (c .fst)) ∙ c .snd .fst ∙ fits-degree)
        (sym (S.At.may d 3 (c .fst)) ∙ c .snd .snd)
      o = result .fst
      eq = result .snd

    count-canonical : (i : I.Index) → Count.count (triple (O.canonical i .fst)) ≡ i .fst
    count-canonical i = C.Construction.representative (d · d) 3 (i .fst , i .snd .fst) .snd

    unique : isProp I.Index
    unique i k = Σ≡Prop I.fits-is-prop (sym (count-canonical i)
      ∙ Count.same-count (triple (O.canonical i .fst)) (triple (O.canonical k .fst))
          (bases i .fst) (bases k .fst) (Table.map₃ Table.endpoint candidate) (bases i .snd) (bases k .snd)
      ∙ count-canonical k)

  basis-index : isContr I.Index
  basis-index = O.numeric target-word , unique (O.numeric target-word)

  equivalence : AbGroupEquiv AC.Scalars (May.InDegree.Associated.FirstPagePositive d 3 2)
  equivalence = compGroupEquiv (Support.Construction.Point.equiv I.Index AC.Scalars basis-index) I.equivalence

  generator : equivalence .fst .fst true ≡ O.class target-word
  generator = O.on-ordered target-word
