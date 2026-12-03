{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayPrimitiveComparison where

-- Two independent weight-four leading classes cannot both bound if
-- primitive leading classes above weight five occur only in weight
-- seven there and have at most one nonzero value. This is a descent
-- argument in the original bounded filtered complex.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.MayPrimitiveDescent as D
import HopfInvariantOne.Algebra.MayLeadingDifference as Difference

module Construction (d : ℕ) where
  module P = D.Construction d
  private
    module F = P.F
    module Q = P.Second 6
    module Z = AbGroupStr (F.Filtered 4 4 .snd)
  module WithBounds
    (high : (s : ℕ) (x : P.Second.Homology (7 + s) .fst) → x ≡ P.Second.Hg.0g (7 + s))
    (six : (x : P.Second.Homology 5 .fst) → x ≡ P.Second.Hg.0g 5)
    (seven : (x y : Q.Homology .fst) → ¬ (x ≡ Q.Hg.0g) → ¬ (y ≡ Q.Hg.0g) → x ≡ y) where
    private module Reduce = P.WithBound high six
    module Targets (z t : F.Filtered 4 4 .fst)
      (first : P.Primitive 5 z → ⊥) (second : P.Primitive 5 t → ⊥)
      (mixed : P.Primitive 5 (z Z.- t) → ⊥) where
      private
        fixed : P.Primitive 7 z → P.Primitive 7 t → ⊥
        fixed x y = PT.rec isProp⊥ (λ b → PT.rec isProp⊥ mixed (Reduce.six-to-five (z Z.- t) b))
          (M.Z.same-boundary vanishes)
          where
          module X = P.At 5 (P.four-below 1) z x
          module Y = P.At 5 (P.four-below 1) t y
          nx : ¬ (X.label ≡ Q.Hg.0g)
          nx h = PT.rec isProp⊥ (λ b → PT.rec isProp⊥ first (Reduce.six-to-five z b)) (X.lower h)
          ny : ¬ (Y.label ≡ Q.Hg.0g)
          ny h = PT.rec isProp⊥ (λ b → PT.rec isProp⊥ second (Reduce.six-to-five t b)) (Y.lower h)
          module M = Difference.Construction.From d 5 1 (x .fst) (y .fst) X.lower-z Y.lower-z (x .snd) (y .snd)
          vanishes : Q.class M.Z.second ≡ Q.Hg.0g
          vanishes = M.second-class ∙ cong (Q.Hg._- Y.label) (seven X.label Y.label nx ny) ∙ Q.Hg.+InvR Y.label

      incompatible : P.Unbounded z → P.Unbounded t → ⊥
      incompatible x y = PT.rec isProp⊥ (λ a → PT.rec isProp⊥ (fixed a) (Reduce.from-unbounded t y)) (Reduce.from-unbounded z x)
