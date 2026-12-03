{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseThirdLineBound where

-- The actual third-line second page in degree 3·2^j+1 and weight
-- 4+s. The eleven measured coordinates leave only the square label,
-- and the square can occur only at weight seven.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.Algebra.MaySparseCoordinateBound as Bound
import HopfInvariantOne.Algebra.SparseTripleIndex as Id
import HopfInvariantOne.Algebra.SparseMayCycleRows as Rows

module Construction (r s : ℕ) where
  private
    p = 2 + s
    w = 4 + s
    module I = Id.Construction r w
    module B = Bound.Construction (Id.sparseDegree r) p
    no-three : ¬ (w ≡ 3)
    no-three eq = N.snotz (N.injSuc (N.injSuc (N.injSuc eq)))
    module L = B.WithLabels I.label I.injective (λ i h → no-three (I.neighbour-weight i h))
    module Answer = L.WithRows (Rows.Construction.silent r p)
  module Q = B.Q
  open Answer public using (unique-nonzero)
  outside-seven : ¬ (w ≡ 7) → (x : Q.Homology .fst) → x ≡ Q.Hg.0g
  outside-seven absent = Answer.outside (λ i h → absent (I.square-weight i h))
