{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseCobarPair where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.SparsePrimitiveBounds as Bounds
import HopfInvariantOne.Algebra.MayPrimitiveBounds as Generic
import HopfInvariantOne.Algebra.SparseTripleIndex as Index
import HopfInvariantOne.Algebra.MayPrimitiveComparison as Comparison
import HopfInvariantOne.Algebra.MayWeightFourTargets as T
import HopfInvariantOne.Algebra.SparseFourthTargets as Targets
import HopfInvariantOne.Algebra.SparseFourthWords as Words
import HopfInvariantOne.Algebra.AtomicPermanentCycles as Atoms
import HopfInvariantOne.Algebra.MilnorBigraded as BG

module Construction (r : ℕ) where
  private
    module W = Words.Construction r using (d; module First; module Second; uncut₁; uncut₂)
    d = W.d
    module P = Comparison.Construction d using (module WithBounds)
    module A = Targets.Construction r using (first; second; first-nonzero; second-nonzero; mixed-nonzero)
    module V = T.Construction d using (cochain; no-low-primitive; difference)
    b : Generic.InDegree.Bounds d
    b = subst Generic.InDegree.Bounds (Index.degree-equation r) (Bounds.Construction.bounds r)
    module H = BG.Cohomology d 3 using (Cycles; class; class-zero→image; module Hg)
    module B = P.WithBounds (b .fst) (b .snd .fst) (b .snd .snd) using (module Targets)
    module Pair = B.Targets (V.cochain A.first) (V.cochain A.second)
      (V.no-low-primitive A.first A.first-nonzero)
      (V.no-low-primitive A.second A.second-nonzero)
      (V.no-low-primitive (V.difference A.first A.second) A.mixed-nonzero) using (incompatible)
  incompatible = Pair.incompatible

  first second : H.Cycles .fst
  first = Atoms.Construction.cycle d 3 3 W.First.checked W.uncut₁
  second = Atoms.Construction.cycle d 3 3 W.Second.checked W.uncut₂

  cannot-both-vanish : H.class first ≡ H.Hg.0g → H.class second ≡ H.Hg.0g → ⊥
  cannot-both-vanish e f =
    PT.rec isProp⊥ (λ { (a , da) → PT.rec isProp⊥
      (λ { (b , db) → incompatible (a , cong fst da) (b , cong fst db) })
      (H.class-zero→image second f) }) (H.class-zero→image first e)
