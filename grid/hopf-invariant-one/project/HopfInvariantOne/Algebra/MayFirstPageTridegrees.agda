{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayFirstPageTridegrees where

-- The actual positive May E₁ group in each tridegree has the finite,
-- explicitly weighted count-vector basis of edge monomials. The three
-- constraints are ordinary natural-number equations; no enumeration
-- or claim about higher-page ranks is an assumption of the theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Nat.Properties using (isSetℕ)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.Bool.Properties using (isSetBool)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.FinSet using (isFinSet; isFinSetBool; EquivPresIsFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ; isFinSet≡)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as DS
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindex
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorFiniteIndices as Fin
import HopfInvariantOne.Algebra.RectangularAtomicGrading as Numeric
import HopfInvariantOne.Algebra.RectangularBidegreeIndices as Word
import HopfInvariantOne.Algebra.RectangularBarCohomology as Bar
import HopfInvariantOne.Algebra.MayRectangularCohomology as MayBasis
import HopfInvariantOne.Algebra.MayBigraded as Actual

module Construction (d p q : ℕ) where
  private
    n = d · d
    w = suc p
    h = suc q
    tag = Word.tag d w
  module Edge = Numeric.Construction d d
  internalDegree = Numeric.sumCounts n Edge.Graded.cost-index
  mayWeight = Numeric.sumCounts n Edge.May.cost-index
  length = E.degree n

  Fits : E.Index n → Type₀
  Fits a = (length a ≡ h) × (internalDegree a ≡ d) × (mayWeight a ≡ w)
  fits-is-prop : (a : E.Index n) → isProp (Fits a)
  fits-is-prop a = isProp× (isSetℕ _ _) (isProp× (isSetℕ _ _) (isSetℕ _ _))

  Index = Σ[ a ∈ E.Index n ] Fits a

  to-words : Index → MayBasis.Construction.Index d p q
  to-words (a , l , deg , wei) = (a , l) , Word.tag-complete d w _ _
    (Edge.degree-count h (a , l) ∙ deg) (Edge.weight-count h (a , l) ∙ wei)

  from-words : MayBasis.Construction.Index d p q → Index
  from-words (a , f) = a .fst , a .snd ,
    (sym (Edge.degree-count h a) ∙ reflect .fst) , (sym (Edge.weight-count h a) ∙ reflect .snd)
    where
    reflect = Word.tag-sound d w _ _ f

  index-equivalence : Index ≃ MayBasis.Construction.Index d p q
  index-equivalence = isoToEquiv (iso to-words from-words
    (λ x → Σ≡Prop (λ _ → isSetBool _ _) (Σ≡Prop (λ _ → isSetℕ _ _) refl))
    (λ x → Σ≡Prop fits-is-prop refl))

  finite : isFinSet Index
  finite = EquivPresIsFinSet (invEquiv index-equivalence)
    (isFinSetΣ (_ , Fin.Construction.count-finite n h)
      (λ a → _ , isFinSet≡ (_ , isFinSetBool) (Bar.Construction.chosen d d tag q a) true))

  module Basis = DS.Construction Index (λ _ → AC.Scalars)
  private module Change = Reindex.Reindex Index (MayBasis.Construction.Index d p q) index-equivalence AC.Scalars

  equivalence : AbGroupEquiv Basis.Total (Actual.InDegree.Associated.FirstPagePositive d w q)
  equivalence = compGroupEquiv Change.equivalence (MayBasis.Construction.equivalence d p q)

  on-basis : (a : Index) → equivalence .fst .fst (Basis.basis a .fst true)
    ≡ Actual.InDegree.Associated.Cohomology.class d w q
        (MayBasis.Construction.representative d p q (to-words a) , MayBasis.Construction.closed d p q (to-words a))
  on-basis a = MayBasis.Construction.on-basis d p q (to-words a)
