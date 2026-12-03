{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.UniformCobarNonvanishing where

-- The named product h₀hⱼ³ in normalized Milnor cobar cohomology is
-- nonzero for every j = 4+r.  The initial j=4 case is the checked
-- degree-49 certificate, and the whole tail follows from May descent.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.CobarFourProductWord as Product
import HopfInvariantOne.Algebra.SparseFourthWords as Words
import HopfInvariantOne.Algebra.SparseCobarPair as Pair
import HopfInvariantOne.Algebra.SparseCobarNonvanishing as Sparse
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorBigradedNonvanishing as Named
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorCoassociativity as Coassoc
import HopfInvariantOne.Algebra.CubicWordLifts as L

private
  degree-count : (s : ℕ) → ((1 + s) + s) + s ≡ 3 · s + 1
  degree-count s = solveℕ!

module Tail (r : ℕ) where
  private
    module W = Words.Construction r using (j; d; module First)
    module P = Product.Construction 0 W.j W.j W.j using (degree; cycle; class-computes; raw)
    module C = BG.Cohomology P.degree 3 using (class-zero→image; module Hg; boundaryHom)
    module H = BG.Cohomology W.d 3 using (class; module Hg; image→class-zero; boundaryHom; cycle≡)
    x = Pair.Construction.first r
    same-degree : P.degree ≡ W.d
    same-degree = cong (λ a → ((1 + a) + a) + a) (Coassoc.twoPower-agrees W.j) ∙ degree-count _
    transfer : (b : BG.N P.degree 3 .fst) → C.boundaryHom .fst b ≡ P.cycle → H.class x ≡ H.Hg.0g
    transfer b h = H.image→class-zero x PT.∣ b′ , checked ∣₁
      where
      lift-b = L.cast-degree {n = 3} {p = b .fst .fst} same-degree (b , refl)
      b′ = lift-b .fst
      checked : H.boundaryHom .fst b′ ≡ x
      checked = H.cycle≡ {x = H.boundaryHom .fst b′} {y = x}
        (kerGroup≡ (BG.discard W.d 4) (kerGroup≡ (MN.Normalized.tests 4)
          (cong (Full.d 3 .fst) (lift-b .snd) ∙ cong (λ a → a .fst .fst .fst) h
             ∙ P.raw ∙ sym W.First.raw)))

  nonzero : Named.word₄ 0 W.j W.j W.j ≡ C.Hg.0g → ⊥
  nonzero p = PT.rec isProp⊥ (λ { (b , h) → Sparse.Construction.nonzero r (transfer b h) })
    (C.class-zero→image P.cycle (P.class-computes ∙ p))

h₀hⱼ³-nonzero : (r : ℕ) → let j = 4 + r in Named.word₄ 0 j j j ≡
  BG.Cohomology.Hg.0g (Product.Construction.degree 0 j j j) 3 → ⊥
h₀hⱼ³-nonzero zero = Named.h₀h₄³-nonzero
h₀hⱼ³-nonzero (suc r) = Tail.nonzero r
