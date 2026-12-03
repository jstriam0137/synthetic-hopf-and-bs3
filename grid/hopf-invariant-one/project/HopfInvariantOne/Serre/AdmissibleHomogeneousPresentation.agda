{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Serre.AdmissibleHomogeneousPresentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (zero-<suc; ≤-refl)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.DirectSumEquivalences as Re
import HopfInvariantOne.Algebra.DirectSumSelection as Sum
import HopfInvariantOne.Algebra.AdmissibleSimpleSystem as Old
import HopfInvariantOne.Serre.AdmissibleSliceMonomial as Window

module At (k d : ℕ) where
  module A = Old.At (suc k) d zero-<suc using (module P; module S; actual-index)
  module P = A.P using (Homogeneous; Monomial; degree; monomial; module Level)
  module W = Window.At k d using (Slice; module In)
  Slice = W.Slice d
  module D = Sum.Construction Slice (λ _ → Scalars) using (Total; basis)
  module F = W.In d ≤-refl using (monomials)
  Full = Σ[ m ∈ P.Monomial ] P.degree m ≡ d
  named : Slice ≃ Full
  named = F.monomials
  private
    index = compEquiv named (isoToEquiv A.actual-index)
    module Reindex = Re.Reindex Slice A.S.D.Index index Scalars using (equivalence)
  abstract
    presentation : AbGroupEquiv D.Total (P.Homogeneous d)
    presentation = compGroupEquiv Reindex.equivalence A.S.equivalence
    at-mask : (u : Slice) → presentation .fst .fst (D.basis u .fst true) ≡ P.monomial d (named .fst u .fst) (named .fst u .snd)
    at-mask u = kerGroup≡ (P.Level.discard d) {x = A.S.equivalence .fst .fst (A.S.D.Basis.basis (index .fst u) .fst true)}
      {y = P.monomial d (named .fst u .fst) (named .fst u .snd)} (A.S.on-basis (index .fst u))
