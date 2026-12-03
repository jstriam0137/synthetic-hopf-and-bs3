{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.PolynomialCoefficients where

-- Actual coefficient extraction from the monomial presentation. In
-- particular distinct commutative monomials remain distinct polynomials,
-- and no basis monomial is zero.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; isSetℕ; _+_; +-comm; +-zero; +-assoc)
open import Cubical.Relation.Nullary
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.Properties as DSP
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.PolynomialMonomials as PM
open import HopfInvariantOne.Algebra.MonomialEquality using (discreteMonomial)

module Construction (I : Type₀) (discreteI : Discrete I) where
  module Presentation = PM.Construction I
  open Presentation
  private
    R = CP.PolynomialRing I
    B = CommRing→AbGroup BoolCR
  module P = CommRingStr (R .snd)
  module B = CommRingStr (BoolCR .snd)

  abstract
    monomial-discrete : Discrete Monomial
    monomial-discrete = discreteMonomial discreteI

  module Projection = DSP.DecIndec-BaseProperties Monomial monomial-discrete
    (λ _ → Bool) (λ _ → B .snd)

  projection : Monomial → AbGroupHom (CommRing→AbGroup Coefficients) B
  projection m = Projection.πₖ m , makeIsGroupHom (λ _ _ → refl)

  coefficient-hom : Monomial → AbGroupHom (CommRing→AbGroup R) B
  coefficient-hom m .fst p = Projection.πₖ m (encode .fst p)
  coefficient-hom m .snd = makeIsGroupHom λ p q →
    cong (Projection.πₖ m) (IsCommRingHom.pres+ (encode .snd) p q)

  coefficient : Monomial → R .fst → Bool
  coefficient m = coefficient-hom m .fst

  coefficient-self : (m : Monomial) → coefficient m (monomial-value m) ≡ true
  coefficient-self m = cong (Projection.πₖ m) (encode-monomial m) ∙ Projection.πₖ-id true

  coefficient-other : (m n : Monomial) → ¬ (m ≡ n)
    → coefficient m (monomial-value n) ≡ false
  coefficient-other m n unequal = cong (Projection.πₖ m) (encode-monomial n)
    ∙ Projection.πₖ-0g true unequal

  monomial-nonzero : (m : Monomial) → monomial-value m ≡ P.0r → ⊥
  monomial-nonzero m p = false≢true
    (sym (IsGroupHom.pres1 (coefficient-hom m .snd))
     ∙ sym (cong (coefficient m) p) ∙ coefficient-self m)

  monomial-injective : (m n : Monomial) → monomial-value m ≡ monomial-value n → m ≡ n
  monomial-injective m n p with monomial-discrete m n
  ... | yes equal = equal
  ... | no unequal = Empty.rec (false≢true
    (sym (coefficient-other m n unequal) ∙ sym (cong (coefficient m) p) ∙ coefficient-self m))

-- Additive monomial degrees are defined on the actual commutative HIT,
-- so a change of expression or permutation cannot change the degree.
module Degree (I : Type₀) (onVariables : I → ℕ) where
  value : FCM.FreeComMonoid I → ℕ
  value = FCM.Rec.f isSetℕ onVariables 0 _+_ +-comm +-zero (λ _ → refl) +-assoc
