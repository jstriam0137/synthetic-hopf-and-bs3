{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableProjectiveMilnorDual where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.FinSet.Base using (isFinOrd; isFinOrd→isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinOrd)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteCoordinateDuality as Dual
import HopfInvariantOne.Algebra.AdmissibleEnumeration as Fin
import HopfInvariantOne.Geometry.StableProjectiveMilnorReaders as Readers
import HopfInvariantOne.Geometry.MilnorTensorWordEntries as Tests

module InWindow (k d : ℕ) (small : d < suc k) where
  module R = Readers.InWindow k d small using (H; t; label; chart; coordinate; multiplicity; module Milnor)
  Index = R.Milnor.Exponents
  order : isFinOrd Index
  order = EquivPresIsFinOrd (invEquiv (isoToEquiv R.Milnor.iso)) (Fin.InDegree.enumeration d)
  module D = Dual.At Index (isFinOrd→isFinSet order) using (module D; module From)
  module C = D.From R.H R.chart using (equivalence; on-generator; coord)
  basis : AbGroupEquiv D.D.S.Total (HomAbGroup R.H Scalars)
  basis = C.equivalence
  on-monomial : (u : Index) (x : R.H .fst) →
    basis .fst .fst (D.D.S.basis u .fst true) .fst x ≡ Tests.At.raw k (R.label (Iso.fun R.Milnor.iso u)) R.t .fst x
  on-monomial u x = cong (λ h → h .fst x) (C.on-generator u) ∙ R.coordinate x u
