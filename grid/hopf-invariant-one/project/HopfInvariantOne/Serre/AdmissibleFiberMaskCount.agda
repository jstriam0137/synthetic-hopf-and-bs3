{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Serre.AdmissibleFiberMaskCount where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; zero-<suc)
open import Cubical.Data.FinSet.Base using (isFinOrd)
import Cubical.Data.SumFin.Base as Ord
import HopfInvariantOne.Serre.AdmissibleFiberMaskWindow as Window
import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite as Model

module At (k D t : ℕ) (le : t ≤ D) where
  module W = Window.At k D using (Slice)
  module M = Model.At (suc k) t zero-<suc using (module A; enumeration)
  open Model.At (suc k) t zero-<suc public using (rank)
  abstract
    ordering : W.Slice t ≃ Ord.Fin rank
    ordering = compEquiv (Window.At.In.monomials k D t le)
      (compEquiv (invEquiv M.A.B.binary-index) (M.enumeration .snd))
  labels : isFinOrd (W.Slice t)
  labels = rank , ordering
