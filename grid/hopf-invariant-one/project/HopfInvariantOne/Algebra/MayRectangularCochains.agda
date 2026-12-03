{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayRectangularCochains where

-- Source and target are independently defined: a split F₂ subgroup of
-- the finite exterior bar dual, and the actual normalized internally
-- graded Milnor filtration quotient. Their cochain equivalence sends
-- each selected word to the literal class of its encoded polynomial.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.RectangularBidegreeIndices as Indices
import HopfInvariantOne.Algebra.MayBigradedBasis as Basis
import HopfInvariantOne.Algebra.MayBigraded as May

module Construction (d p q : ℕ) where
  private
    tag = Indices.tag d (suc p)

  Bar : AbGroup ℓ-zero
  Bar = Indices.Construction.Selected.Selected.Group d (suc p) q
  Gr : AbGroup ℓ-zero
  Gr = May.InDegree.Associated.Gr d (suc p) q

  equivalence : AbGroupEquiv Bar Gr
  equivalence = compGroupEquiv (Indices.Construction.cochain-basis d (suc p) q) (Basis.Positive.equivalence d p q)

  on-word : (v : Indices.Construction.WordIndex d (suc p) q)
    → equivalence .fst .fst (Indices.Construction.Selected.toSubset d (suc p) q .fst
        (Indices.Construction.Selected.Basis.basis d (suc p) q v .fst true))
      ≡ Basis.Positive.monomial-class d p q (Indices.Construction.encode d (suc p) q v)
  on-word v = cong (Basis.Positive.equivalence d p q .fst .fst) (Indices.Construction.on-word d (suc p) q v)
    ∙ Basis.Positive.on-basis d p q (Indices.Construction.encode d (suc p) q v)
