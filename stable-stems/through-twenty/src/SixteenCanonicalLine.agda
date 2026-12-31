{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenCanonicalLine where

-- The two C₂ charts are independent of every choice of stable basis.
-- Their common suspension is the unique nonzero class of even Hopf parity.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum as Sum using (_⊎_)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import OrderTwoRigidity using (C₂; select)
import OrderTwoRigidity as R
open import SixteenLowerPassage using (A₁₂; A₁₃; E₁₂; E₁₃; step; injective)
open import SixteenUpperParity using (Stable)
open import SixteenRimDouble using (module J)
open import SixteenRimParity using (from-thirteen; parity; off; exact; by-eta; right)
open import SixteenIntegral using (sixteenth-stem)
import SixteenThroughTwelve as Upper
import SixteenRimColumn
import FifteenUpperClosed
open IsGroupHom

twenty-nine-thirteen : GroupEquiv C₂ A₁₃
twenty-nine-thirteen = select
  (T.map Upper.Given.twenty-nine-thirteen (sixteenth-stem 0))

twenty-eight-twelve : GroupEquiv C₂ A₁₂
twenty-eight-twelve = compGroupEquiv twenty-nine-thirteen (invGroupEquiv step)

module Thirteen = R.With twenty-nine-thirteen using (cases; generator; nonzero)
module Twelve = R.With twenty-eight-twelve
y : fst Stable
y = fst from-thirteen Thirteen.generator

private module Column = SixteenRimColumn.At FifteenUpperClosed.mono using (joint)

abstract
  compatible : fst E₁₂ Twelve.generator ≡ Thirteen.generator
  compatible = cong (λ e → fst (fst e) fone)
    (R.unique-chart (compGroupEquiv twenty-eight-twelve step) twenty-nine-thirteen)

  mono : isInjective from-thirteen
  mono x p = injective x (Column.joint (fst E₁₃ x)
    (Upper.kernel (fst E₁₃ x) p) (J.suspends x))

  nonzero : ¬ (y ≡ 1π' 34)
  nonzero p = Thirteen.nonzero (mono _ p)

  even : isInKer parity y
  even = off Thirteen.generator

  cases : (x : fst Stable) → isInKer parity x →
    T.∥ (x ≡ 1π' 34) ⊎ (x ≡ y) ∥₁
  cases x p = T.map (λ { (v , q) → Sum.map
    (λ t → sym q ∙ cong (fst from-thirteen) t ∙ pres1 (snd from-thirteen))
    (λ t → sym q ∙ cong (fst from-thirteen) t) (Thirteen.cases v) }) (exact x p)

  unique : (x : fst Stable) → isInKer parity x → ¬ (x ≡ 1π' 34) → x ≡ y
  unique x p nz = T.rec (S.squash₂ _ _) (Sum.rec (λ z → Empty.rec (nz z)) (λ q → q)) (cases x p)

  eta-product : ∀ x → ¬ (right x ≡ 1π' 34) → right x ≡ y
  eta-product x = unique (right x) (by-eta x)
