{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.AdmissibleCobarDiagonalRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Cardinality using (cardEquiv)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.FiniteDiagonalCardinality as Filtration
import HopfInvariantOne.Algebra.CobarCountSlices as Slices
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Finite
import HopfInvariantOne.Serre.AdmissibleCobarHilbert as H
import HopfInvariantOne.Serre.BorelAdmissibleFactors as Factors
import HopfInvariantOne.Serre.AdmissibleCobarCountRank as Count

module At (k D d : ℕ) (bound : d ≤ suc D) where
  module K = H.At k D using (weights)
  slots = Factors.At.count k D
  module S = Slices.At slots K.weights using (Slice; module Selected; positive; zero-slice)
  module Counts = Count.At k D d bound using (cobar; cardinality)
  ByLength : ℕ → Type₀
  ByLength r = Σ[ t ∈ ℕ ] (r + t ≡ d) × S.Slice r t
  X : FinSet ℓ-zero
  X = Σ ℕ ByLength , isFinOrd→isFinSet Counts.cobar
  module R = Filtration.At X fst using (Row; bound)
  private
    witness : ∀ r t → r + t ≡ d → isContr (Σ[ u ∈ ℕ ] r + u ≡ d)
    witness r t p = (t , p) , λ { (u , q) → Σ≡Prop (λ _ → isSetℕ _ _) (inj-m+ {m = r} (p ∙ sym q)) }
    regroup : ∀ r → Iso (ByLength r) (Σ[ z ∈ (Σ[ t ∈ ℕ ] r + t ≡ d) ] S.Slice r (z .fst))
    Iso.fun (regroup r) (t , p , a) = (t , p) , a
    Iso.inv (regroup r) ((t , p) , a) = t , p , a
    Iso.sec (regroup r) _ = refl
    Iso.ret (regroup r) _ = refl
  exact : ∀ r t → r + t ≡ d → R.Row r .fst ≃ S.Slice r t
  exact r t p = compEquiv (invEquiv (fiberProjEquiv ℕ ByLength r))
    (compEquiv (isoToEquiv (regroup r)) (Σ-contractFst {B = λ z → S.Slice r (z .fst)} (witness r t p)))
  positive : ∀ q t → suc q + t ≡ d → R.Row (suc q) .fst ≃ S.Selected.Index q t
  positive q t p = compEquiv (exact (suc q) t p) (isoToEquiv (invIso (S.positive q t)))
  zero-row : R.Row 0 .fst ≃ (0 ≡ d)
  zero-row = compEquiv (exact 0 d refl) (isoToEquiv (S.zero-slice d))
  total : (size : ℕ → ℕ) (m : ℕ) → (∀ j → j < m → size j ≤ 2 ^ card (R.Row j)) →
    Filtration.product size 0 m ≤ 2 ^ Finite.At.rank (2 + k) d zero-<suc
  total size m rows = subst (Filtration.product size 0 m ≤_) (cong (2 ^_) Counts.cardinality) (R.bound size m rows)
