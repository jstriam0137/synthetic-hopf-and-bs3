{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangCobarTargets where

-- The threefold products required as Wang targets are genuinely
-- nonzero in normalized homogeneous Milnor cobar cohomology. The
-- base case is h₀h₃² at (s,t)=(3,17).
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.MilnorQuarticRelation as Relation
import HopfInvariantOne.Algebra.UniformCobarNonvanishing as Uniform
import HopfInvariantOne.Algebra.MilnorBigradedNonvanishing as Named
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as G
import HopfInvariantOne.Algebra.MilnorBigradedProduct as Product
import HopfInvariantOne.Algebra.MilnorProjection as MP

module At (r : ℕ) where
  n = 3 + r
  j = 4 + r
  k = 5 + r
  degree₃ = (1 + MP.twoPower n) + MP.twoPower n
  private module C = Relation.At n using (quartic; module Cast; module B)

  quartic-nonzero : Named.word₄ 0 n n k ≡ BG.Cohomology.Hg.0g C.B.degree 3 → ⊥
  quartic-nonzero p = Uniform.h₀hⱼ³-nonzero r
    (C.quartic ∙ cong C.Cast.onHomology p ∙ IsGroupHom.pres1 (C.Cast.onHomologyHom .snd))

  target-nonzero : Named.word₃ 0 n n ≡ BG.Cohomology.Hg.0g degree₃ 2 → ⊥
  target-nonzero p = quartic-nonzero
    (cong (multiply .fst) p ∙ IsGroupHom.pres1 (multiply .snd))
    where multiply = Product.Construction.leftLinear degree₃ (MP.twoPower k) 2 0 (G.class k)

base-nonzero : Named.word₃ 0 3 3 ≡ BG.Cohomology.Hg.0g 17 2 → ⊥
base-nonzero = At.target-nonzero 0
