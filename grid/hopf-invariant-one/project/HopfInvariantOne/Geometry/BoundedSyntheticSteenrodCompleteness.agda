{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedSyntheticSteenrodCompleteness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; zero-<suc)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Geometry.BoundedSyntheticAdmissibleBasis as Chart
import HopfInvariantOne.Geometry.EMAdmissiblePolynomialEvaluation as Polynomial
import HopfInvariantOne.Algebra.AdmissiblePolynomialBasis as Basis
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as Sq

module PolynomialDegree (k d : ℕ) where
  module E = Polynomial.At k d using (epsilon; Source; H; module From)
  abstract
    is-equivalence : isEquiv (E.epsilon .fst)
    is-equivalence = E.From.is-equivalence (Chart.basis k d)
  equivalence : AbGroupEquiv E.Source E.H
  equivalence = (E.epsilon .fst , is-equivalence) , E.epsilon .snd

-- The stable range excludes all products of two positive generators.
-- The displayed map sends a basis vector to its actual Steenrod word.
module InWindow (k d : ℕ) (small : d < suc k) where
  n = suc k
  t = n + d
  module B = Basis.InWindow n d zero-<suc small using (word-basis; basis-generator; module W; module P; module B)
  module E = Polynomial.At k t using (Source; epsilon; H; on-monomial)
  module U = Sq.Universal n using (generator; module C)
  private
    tagged : E.Source .fst → U.C.Class
    tagged z = t , E.epsilon .fst z
    polynomial-word : (i : BasisWord d) → B.word-basis .fst .fst (B.B.basis i .fst true)
      ≡ B.P.monomial t (B.W.to-monomial i .fst) (B.W.to-monomial i .snd)
    polynomial-word i = kerGroup≡ (B.P.Level.discard t) (B.basis-generator i)
  abstract
    equivalence : AbGroupEquiv B.B.Total E.H
    equivalence = compGroupEquiv B.word-basis (PolynomialDegree.equivalence k t)
    on-word : (i : BasisWord d) → Path U.C.Class
      (t , equivalence .fst .fst (B.B.basis i .fst true)) (U.generator (i .fst))
    on-word i = cong tagged (polynomial-word i)
      ∙ E.on-monomial (B.W.to-monomial i .fst) (B.W.to-monomial i .snd)
