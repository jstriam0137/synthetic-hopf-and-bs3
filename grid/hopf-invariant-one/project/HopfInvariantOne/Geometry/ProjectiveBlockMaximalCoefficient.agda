{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveBlockMaximalCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; false)
import Cubical.Data.FinData as F
import Cubical.Data.Empty as E
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
import HopfInvariantOne.Algebra.SquarefreeBlockCoefficient as Block
import HopfInvariantOne.Algebra.SquarefreeRouteReads as Transfer
import HopfInvariantOne.Geometry.ProjectiveBlockReindex as Reindex
open import HopfInvariantOne.Geometry.ProjectiveBlockProducts using (allFinite)

module At (n : ℕ) (a b : Mask n) where
  module B = Block.At n using (Slot; match; module Pair)
  module X = B.Pair a b using (Reads; module Terms; module Slots; module From)
  module A = Transfer.At n a b using (m; e; route-of; module R; module From)
  module P = Reindex.Pair a b using (formula)
  module From (value : A.R.Route a → F.Fin A.m → F.Fin n → Bool)
    (vacant : ∀ r i h → ((x : B.Slot a) → A.R.assign a r x ≡ i → E.⊥) → value r i h ≡ false)
    (singleton : ∀ r x h → ((y : B.Slot a) → A.R.assign a r y ≡ A.R.assign a r x → y ≡ x) →
      value r (A.R.assign a r x) h ≡ B.match (x .fst) h) where
    module T = A.From value vacant singleton using (reads; cell)
    reads : X.Reads
    reads = T.reads
    term : A.R.Route a → Bool
    term r = allFinite A.m (λ j → value r j (A.e .fst j .fst))
    coefficient : Reindex.Pair.R.fold a b a Scalars term ≡ X.From.coefficient reads
    coefficient = P.formula (λ r j → value r j (A.e .fst j .fst))
      ∙ cong X.Terms.parity (funExt λ f → cong X.Slots.all (funExt λ y →
        cong (λ z → value (A.route-of f) (invEq A.e y) (z .fst)) (secEq A.e y)))
