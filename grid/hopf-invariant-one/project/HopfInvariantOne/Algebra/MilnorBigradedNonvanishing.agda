{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorBigradedNonvanishing where

-- The nonzero product h_0 h_4^3 lies in the actual (s,t)=(4,49)
-- component of normalized Milnor cobar cohomology. The comparison to
-- Steenrod Ext is not assumed by this statement.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.MilnorProjection as Projection
import HopfInvariantOne.Algebra.MilnorNormalized as Normalized
import HopfInvariantOne.Algebra.MilnorGenerators as Generators
import HopfInvariantOne.Algebra.MilnorCohomologyProduct as Ungraded
import HopfInvariantOne.Algebra.MilnorProductNonvanishing as Nonvanishing
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as G
import HopfInvariantOne.Algebra.MilnorBigradedProduct as Product

forget-generator : (j : ℕ)
  → Product.forget (Projection.twoPower j) 0 .fst (G.class j) ≡ Generators.h-class j
forget-generator j = cong (Ungraded.H.class 0) (Ungraded.H.cycle≡ 0 refl)

word₂ : (i j : ℕ) → BG.CohomologyPositive (Projection.twoPower i + Projection.twoPower j) 1 .fst
word₂ i j = Product.product (Projection.twoPower i) (Projection.twoPower j) 0 0 (G.class i) (G.class j)

word₃ : (i j k : ℕ)
  → BG.CohomologyPositive ((Projection.twoPower i + Projection.twoPower j) + Projection.twoPower k) 2 .fst
word₃ i j k = Product.product (Projection.twoPower i + Projection.twoPower j) (Projection.twoPower k)
  1 0 (word₂ i j) (G.class k)

word₄ : (i j k l : ℕ)
  → BG.CohomologyPositive (((Projection.twoPower i + Projection.twoPower j) + Projection.twoPower k)
    + Projection.twoPower l) 3 .fst
word₄ i j k l = Product.product ((Projection.twoPower i + Projection.twoPower j) + Projection.twoPower k)
  (Projection.twoPower l) 2 0 (word₃ i j k) (G.class l)

h₀h₄³ : BG.CohomologyPositive 49 3 .fst
h₀h₄³ = word₄ 0 4 4 4

forget-target : Product.forget 49 3 .fst h₀h₄³ ≡ Nonvanishing.h₀h₄³
forget-target = cong (Ungraded.H.class 3)
  (Ungraded.H.cycle≡ 3 (kerGroup≡ (Normalized.Normalized.tests 4) refl))

h₀h₄³-nonzero : h₀h₄³ ≡ BG.Cohomology.Hg.0g 49 3 → ⊥
h₀h₄³-nonzero equality = Nonvanishing.h₀h₄³-nonzero
  (sym forget-target ∙ cong (Product.forget 49 3 .fst) equality
   ∙ IsGroupHom.pres1 (Product.forget 49 3 .snd))
