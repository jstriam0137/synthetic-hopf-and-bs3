{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Serre.AdmissibleSliceMonomial where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; zero-<suc)
import HopfInvariantOne.Algebra.AdmissibleBinaryWindow as Binary
import HopfInvariantOne.Serre.AdmissibleFiberMaskWindow as Win
import HopfInvariantOne.Serre.BorelAdmissibleFactors as Fd

module At (k D : ℕ) where
  open Win.At k D public using (Slice)
  module In (t : ℕ) (le : t ≤ D) where
    private module Q = Binary.At.In (suc k) D zero-<suc t le using (Mons)
    abstract
      monomials : Slice t ≃ Q.Mons
      monomials = Win.At.In.monomials k D t le
      selected : (m : Slice t) → monomials .fst m .fst ≡ Fd.At.B.encode k D (Fd.At.G.unpack k D (m .fst))
      selected m = refl
