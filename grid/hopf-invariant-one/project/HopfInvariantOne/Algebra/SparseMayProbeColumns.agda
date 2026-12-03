{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseMayProbeColumns where

-- The uniform eleven private probes compute the indicated eleven
-- scalar coordinate sums after the genuine d₁ on *every* input vector.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.SparseTripleIndex as Id
import HopfInvariantOne.Algebra.SparseNumericalRows as N
import HopfInvariantOne.Algebra.SparseFiniteCutProbes as F
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.MayEndpointBasisRows as Actual
import HopfInvariantOne.Algebra.ScalarBasisRead as L

module Construction (r p : ℕ) where
  k = suc p
  w = suc k
  module I = Id.Construction r w
  d = I.d
  module Source = Tri.Construction d k 2
  module Row (q : F.Probe) where
    module A = Actual.Construction d p 2 (E.Gap.project 5 r) (F.row q)
    flag : I.Index → Bool
    flag i = F.match q (I.label i)
    abstract
      answer : (i : Source.Index) → A.energy i ≡ flag i
      answer i = N.Construction.entry r w q i
    module Calculated = A.WithTable flag answer
    open Calculated public using (intertwines; module Read)
