{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AdmissiblePolynomialBasis where

-- An actual basis of the finite homogeneous subgroup of the polynomial
-- HIT, before any identification of that ring with H*(K_n).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (true; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
open import HopfInvariantOne.Algebra.AdmissibleWords
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.AdmissibleEnumeration as Finite
import HopfInvariantOne.Algebra.AdmissiblePolynomialWindow as Window
import HopfInvariantOne.Algebra.PolynomialGrading as Grade
import HopfInvariantOne.Algebra.PolynomialSubsetBasis as Selected
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindexing
import HopfInvariantOne.Algebra.DirectSumSelection as Sum
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coordinates

module InWindow (n d : ℕ) (pos : 0 < n) (small : d < n) where
  module W = Window.Window n d pos small
  module P = Grade.Construction (Strict n) W.variable-degree
  module S = Selected.Construction (Strict n) (P.in-degree (n + d))
  module B = Sum.Construction (BasisWord d) (λ _ → CommRing→AbGroup BoolCR)

  SelectedIndex = S.D.Index

  selectedIso : Iso W.Monomials SelectedIndex
  Iso.fun selectedIso (x , p) = x , P.in-degree-complete (n + d) x p
  Iso.inv selectedIso (x , p) = x , P.in-degree-sound (n + d) x p
  Iso.sec selectedIso _ = Σ≡Prop (λ _ → isSetBool _ _) refl
  Iso.ret selectedIso _ = Σ≡Prop (λ _ → isSetℕ _ _) refl

  indices : BasisWord d ≃ SelectedIndex
  indices = compEquiv W.window-equivalence (isoToEquiv selectedIso)

  private module R = Reindexing.Reindex (BasisWord d) SelectedIndex indices (CommRing→AbGroup BoolCR)

  word-basis : AbGroupEquiv B.Total (P.Homogeneous (n + d))
  word-basis = compGroupEquiv R.equivalence S.equivalence

  basis-generator : (i : BasisWord d)
    → word-basis .fst .fst (B.basis i .fst true) .fst ≡ S.P.monomial-value (W.to-monomial i .fst)
  basis-generator i = S.on-basis (indices .fst i)

  private
    module E = Finite.InDegree d
    module C = Coordinates.Enumerated (BasisWord d) (CommRing→AbGroup BoolCR)
      (E.enumeration .fst) (compEquiv (E.enumeration .snd) (invEquiv FinData≃SumFin))

  coordinates : AbGroupEquiv (P.Homogeneous (n + d)) C.Coordinates
  coordinates = compGroupEquiv (invGroupEquiv word-basis) C.equivalence
