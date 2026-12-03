{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorAdjacentProducts where

-- Both orders of neighboring named h-classes vanish in the genuine
-- normalized homogeneous cobar quotient.  The ascending order uses
-- the commutator primitive as well as the ξ₂ primitive.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.CubicWordLifts as L
import HopfInvariantOne.Algebra.MilnorCubicRelations as Relation
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorBigradedProduct as Product
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as G
import HopfInvariantOne.Algebra.MilnorBigradedNonvanishing as Named

private
  ascending-y : (s : ℕ) → s · 3 ≡ s + (s + s)
  ascending-y s = solveℕ!
  ascending-xy : (s : ℕ) → s · 1 + (s + s) · 1 ≡ s + (s + s)
  ascending-xy s = solveℕ!
  descending-y : (s : ℕ) → s · 3 ≡ (s + s) + s
  descending-y s = solveℕ!

module Word (a b : ℕ) where
  private
    d = MP.twoPower a + MP.twoPower b
    module H = BG.Cohomology d 1 using (cycle≡; class; boundaryHom; image→class-zero; module Hg)
    z = Product.Construction.cycleProduct (MP.twoPower a) (MP.twoPower b) 0 0 (G.cycle a) (G.cycle b)
  from-boundary : (u : BG.N d 1 .fst) → Full.d 1 .fst (u .fst .fst) ≡ Relation.word₂ (Relation.h a) (Relation.h b)
    → Named.word₂ a b ≡ H.Hg.0g
  from-boundary u p = H.image→class-zero z PT.∣ u , H.cycle≡ {x = H.boundaryHom .fst u} {y = z}
    (kerGroup≡ (BG.discard d 2) (kerGroup≡ (MN.Normalized.tests 2)
      (p ∙ cong₂ Relation.word₂ (Relation.h-explicit a) (Relation.h-explicit b)))) ∣₁

module At (n : ℕ) where
  j = suc n
  private
    s = MP.twoPower n
    d = s + MP.twoPower j
    e = MP.twoPower j + s
    module P = AbGroupStr (Full.A 2 .snd)
    module N = AbGroupStr (BG.N d 1 .snd)
    a = Relation.h n
    b = Relation.h j
    ab = Relation.word₂ a b
    ba = Relation.word₂ b a

  descending : Named.word₂ j n ≡ BG.Cohomology.Hg.0g e 1
  descending = Word.from-boundary j n u
    (cong (Full.d 1 .fst) lift-y ∙ Relation.adjacent-boundary n)
    where
    certified = L.cast-degree (descending-y s) (L.y n)
    u = certified .fst
    lift-y = certified .snd

  ascending : Named.word₂ n j ≡ BG.Cohomology.Hg.0g d 1
  ascending = Word.from-boundary n j (u N.+ v)
    (IsGroupHom.pres· (Full.d 1 .snd) (u .fst .fst) (v .fst .fst)
      ∙ cong₂ P._+_ (cong (Full.d 1 .fst) (xy .snd) ∙ Relation.primitive-commutation-boundary n j)
                    (cong (Full.d 1 .fst) (y .snd) ∙ Relation.adjacent-boundary n)
      ∙ sym (P.+Assoc ab ba ba) ∙ cong (P._+_ ab) (Full.double-zero 2 ba) ∙ P.+IdR ab)
    where
    xy = L.cast-degree (ascending-xy s) (L.times (L.x n) (L.x j))
    y = L.cast-degree (ascending-y s) (L.y n)
    u = xy .fst
    v = y .fst
