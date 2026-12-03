{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Serre.AdmissibleSliceMonomialValue where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
import HopfInvariantOne.Serre.AdmissibleSliceMonomial as W
import HopfInvariantOne.Serre.AdmissibleFiberFlatMonomial as Flat
module At (k D : ℕ) where
  module A = W.At k D using (Slice; module In)
  private module F = Flat.At k D using (Monomial; actual; corresponds)
  abstract
    name : (t : ℕ) (le : t ≤ D) (m : A.Slice t) → Path F.Monomial (F.actual (m .fst)) (A.In.monomials t le .fst m .fst)
    name t le m = F.corresponds (m .fst) ∙ sym (A.In.selected t le m)
