{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordDivision where

-- The word tests in stem k also propagate m-divisibility in
-- stem k+1, provided there is no m-torsion in the source at k.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso; GroupIso→GroupEquiv; invGroupIso)
open import RelativeMultiple using (Divisible)
open import PrimaryVanishing using (Free)
import AdditiveAdjunction
import DivisionRange
import WordTest
import DoubleWordRange

module At (g r m : ℕ) where
  module A = DoubleWordRange.At g r m
  module S = A.S
  module W = A.W
  module L = AdditiveAdjunction.On.At S.W (5 + r)
  module K = AdditiveAdjunction.On.At (Ω S.W) (4 + r) using (adj)
  module U = DivisionRange.At m r S.j

  abstract
    from-fibre : Divisible m (π'Gr (3 + r) U.Q.fib) → Free m (π'Gr (3 + r) S.X) →
      Divisible m (π'Gr (4 + r) S.X) → Divisible m (π'Gr (6 + r) S.W)
    from-fibre t u v = DivisionRange.along m (GroupIso→GroupEquiv (invGroupIso (compGroupIso L.adj K.adj)))
      (U.D.divide v t (λ x p _ → u x p))

    lift : A.Test → Free m (π'Gr (3 + r) S.X) →
      Divisible m (π'Gr (4 + r) S.X) → Divisible m (π'Gr (6 + r) S.W)
    lift t u v = DivisionRange.along m (GroupIso→GroupEquiv (invGroupIso (compGroupIso L.adj K.adj)))
      (U.With.from-test (S.connected refl) S.target test (λ x p _ → u x p) v)
      where
      test : U.Test
      test H h = isEquiv→isEmbedding
        (WordTest.On.restriction S.X W.c H (5 + r)
          (W.At.R.H.promote H (9 + r) (t H h)))
