{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenEleven where

-- The whole sixth stem is killed by the attaching map at S¹¹.
-- Consequently the canonical C₂ coordinate on S¹² desuspends uniquely.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Data.Fin.Base using (fone)
open import OrderTwoRigidity using (C₂; unique-chart)
import OrderTwoRigidity as R
open import SixteenLowerPassage using (A₁₁; A₁₂; E₁₁; eleven; module Eleven)
open import SixteenCanonicalLine using (twenty-eight-twelve; module Twelve)
open import ElevenNuSquare using (zero)

abstract
  mono : isInjective E₁₁
  mono x p = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t ∙ zero v })
    (Eleven.Current.preimage (4 , refl) (3 , refl) x p)

step : GroupEquiv A₁₁ A₁₂
step = BijectionIsoToGroupEquiv (bijIso E₁₁ mono eleven)

twenty-seven-eleven : GroupEquiv C₂ A₁₁
twenty-seven-eleven = compGroupEquiv twenty-eight-twelve (invGroupEquiv step)

module Line = R.With twenty-seven-eleven

abstract
  compatible : fst E₁₁ Line.generator ≡ Twelve.generator
  compatible = cong (λ e → fst (fst e) fone)
    (unique-chart (compGroupEquiv twenty-seven-eleven step) twenty-eight-twelve)
