{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.RectangularBarBlocks where

-- The actual exterior bar-dual differential restricts to any collection
-- of internal degrees and May weights, and the projection back to it
-- is a chain map. Consequently the selected complex is a split
-- subcomplex even on its genuine kernel/image cohomology.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as DS
import HopfInvariantOne.Algebra.FiniteMatrixSelection as MS
import HopfInvariantOne.Algebra.ExteriorFiniteIndices as Indices
import HopfInvariantOne.Algebra.ExteriorBarDual as Dual
import HopfInvariantOne.Algebra.ExteriorBarDualCohomology as Cohom
import HopfInvariantOne.Algebra.RectangularBarSupport as Support
import HopfInvariantOne.Algebra.SplitCohomology as Split

module Construction (g b : ℕ) (tag : ℕ → ℕ → Bool) where
  private
    size = g · b
    Word = Support.Construction.Word g b
  keep = Support.Construction.Selection.keep g b tag
  module Sub (q : ℕ) = DS.Construction.Subset (Word q) (λ _ → AC.Scalars) (keep q)

  private
    module R (q : ℕ) = MS.Map.Construction (Word q) (Word (suc q))
      (Indices.Construction.normal-discrete size q) (Indices.Construction.normal-discrete size (suc q))
      (Indices.Construction.normal-finite size (suc q)) (keep q) (keep (suc q))
      (Dual.Construction.d size q) (Support.Construction.Selection.support g b tag q)

  d : (q : ℕ) → AbGroupHom (Sub.Group q) (Sub.Group (suc q))
  d = R.restrict

  d-squared : (q : ℕ) (x : Sub.Group q .fst) → d (suc q) .fst (d q .fst x) ≡ AbGroupStr.0g (Sub.Group (suc (suc q)) .snd)
  d-squared q x = kerGroup≡ (Sub.discard (suc (suc q))) (Dual.Construction.d-squared size q (x .fst))

  complex : (q : ℕ) → HC.ShortComplex ℓ-zero
  complex q .HC.ShortComplex.Incoming = Sub.Group q
  complex q .HC.ShortComplex.Middle = Sub.Group (suc q)
  complex q .HC.ShortComplex.Outgoing = Sub.Group (suc (suc q))
  complex q .HC.ShortComplex.incoming = d q
  complex q .HC.ShortComplex.outgoing = d (suc q)
  complex q .HC.ShortComplex.square-zero = d-squared q

  include : (q : ℕ) → HC.ChainMap (complex q) (Cohom.Construction.complex size q)
  include q .HC.ChainMap.onIncoming = Sub.inclusion q
  include q .HC.ChainMap.onMiddle = Sub.inclusion (suc q)
  include q .HC.ChainMap.onOutgoing = Sub.inclusion (suc (suc q))
  include q .HC.ChainMap.incoming-square x = refl
  include q .HC.ChainMap.outgoing-square x = refl

  project : (q : ℕ) → HC.ChainMap (Cohom.Construction.complex size q) (complex q)
  project q .HC.ChainMap.onIncoming = Sub.project q
  project q .HC.ChainMap.onMiddle = Sub.project (suc q)
  project q .HC.ChainMap.onOutgoing = Sub.project (suc (suc q))
  project q .HC.ChainMap.incoming-square = R.projection-natural q
  project q .HC.ChainMap.outgoing-square = R.projection-natural (suc q)

  module Homology (q : ℕ) = Split.Construction (complex q) (Cohom.Construction.complex size q)
    (include q) (project q) (Sub.retract (suc q))
