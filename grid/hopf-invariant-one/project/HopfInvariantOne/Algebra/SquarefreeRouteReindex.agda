{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.SquarefreeRouteReindex where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
import Cubical.Data.FinData as F
import Cubical.Data.Empty as E
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
import HopfInvariantOne.Algebra.SquarefreeBlockCoefficient as Blocks
import HopfInvariantOne.Algebra.SquarefreeBlockRoutes as Routes
import HopfInvariantOne.Algebra.SquarefreeRouteFold as Fold
import HopfInvariantOne.Algebra.FiniteParityUniqueness as Parity

module Pair {l : ℕ} (a b : Mask l) where
  module B = Blocks.At l using (Slot; order; module Pair)
  module P = B.Pair a b using (Assignment; enumeration; module Terms)
  size = B.order b .fst
  index : F.Fin size ≃ B.Slot b
  index = compEquiv FinData≃SumFin (invEquiv (B.order b .snd))
  module R = Routes.With size using (Route; assign; route; routes-iso)
  module Fd = Fold.With size using (parity; single; additive)
  assignments : R.Route a ≃ P.Assignment
  assignments = compEquiv (isoToEquiv (R.routes-iso a)) (equivΠCod (λ _ → index))
  assignment : R.Route a → P.Assignment
  assignment = assignments .fst
  private
    single : (f : P.Assignment) (h : P.Assignment → Bool) → (∀ g → (g ≡ f → E.⊥) → h g ≡ false) →
      Fd.parity a (h ∘ assignment) ≡ h f
    single f h off = Fd.single a (invEq assignments f) (h ∘ assignment) (λ r ne →
      off (assignment r) (λ eq → ne (sym (retEq assignments r) ∙ cong (invEq assignments) eq))) ∙ cong h (secEq assignments f)
    module U = Parity.At P.enumeration (λ h → Fd.parity a (h ∘ assignment))
      (λ h g → Fd.additive a (h ∘ assignment) (g ∘ assignment)) single using (unique)
  reindex : (h : P.Assignment → Bool) → Fd.parity a (h ∘ assignment) ≡ P.Terms.parity h
  reindex = U.unique
