{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayBigradedFirstBoundary where

-- On an actual normalized homogeneous monomial of exact May weight,
-- d₁ is represented by its literal full cobar boundary in the next
-- lower filtration, whenever that boundary is supplied in the lower
-- group. No choice of a lift survives in the cohomology class.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as Differential
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedBasis as Basis
import HopfInvariantOne.Algebra.MayBigradedSlices as Slice
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full

module Construction (d p : ℕ) where
  private
    k = suc p
    module A = May.InDegree.Associated d
    module F = May.InDegree.Filtration d

  section-on-monomial : (n : ℕ) (i : Basis.Positive.Index d p n)
    → Differential.InDegree.AtWeight.section d p n .fst (Basis.Positive.monomial-class d p n i)
      ≡ Basis.Positive.representative d p n i
  section-on-monomial n i = Slice.Positive.stage-ext d p n
    (Slice.Positive.Q.F.S.select-included d p n (Slice.Positive.Q.exact d p n) (i .fst)
      (Slice.Positive.Q.exact-complete d p n (i .fst) (i .snd .snd .snd)))

  lower-fixed : (n : ℕ) (x : F.Filtered p n .fst)
    → Differential.InDegree.AtWeight.remainder d p n .fst (A.lowerInclusion k n .fst x) ≡ x
  lower-fixed n x = Slice.Positive.stage-ext d p n
    (Slice.Positive.Q.F.Level.fixed d p n p (F.asFiltered p n .fst x))

  step-on-monomial : (n : ℕ) (i : Basis.Positive.Index d p n) (lower : F.Filtered p (suc n) .fst)
    → Full.d n .fst (Basis.Positive.P.monomial-value d p n (i .fst)) ≡ lower .fst .fst .fst
    → Differential.InDegree.step d p n .fst (Basis.Positive.monomial-class d p n i)
      ≡ A.Quotient.class p (suc n) lower
  step-on-monomial n i lower equal = cong (A.Quotient.class p (suc n))
    (cong (Differential.InDegree.AtWeight.remainder d p (suc n) .fst)
      (cong (F.d k n .fst) (section-on-monomial n i)
        ∙ Slice.Positive.stage-ext d p (suc n) {x = F.d k n .fst (Basis.Positive.representative d p n i)}
            {y = A.lowerInclusion k (suc n) .fst lower} equal)
      ∙ lower-fixed (suc n) lower)

  on-class : (n : ℕ) (i : Basis.Positive.Index d p (suc n))
    (closed : A.d k (suc n) .fst (Basis.Positive.monomial-class d p (suc n) i) ≡ AbGroupStr.0g (A.Gr k (suc (suc n)) .snd))
    (lower : F.Filtered p (suc (suc n)) .fst)
    (equal : Full.d (suc n) .fst (Basis.Positive.P.monomial-value d p (suc n) (i .fst)) ≡ lower .fst .fst .fst)
    → Σ[ lower-cycle ∈ A.Cohomology.Cycles p (suc n) .fst ]
       (lower-cycle .fst ≡ A.Quotient.class p (suc (suc n)) lower)
       Cubical.Data.Sigma.× (Differential.InDegree.d₁ d p n .fst (A.Cohomology.class k n (Basis.Positive.monomial-class d p (suc n) i , closed))
               ≡ A.Cohomology.class p (suc n) lower-cycle)
  on-class n i closed lower equal = Differential.InDegree.Induced.onCycles d p n
    (Basis.Positive.monomial-class d p (suc n) i , closed) , step-on-monomial (suc n) i lower equal , refl
