{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenTwelve where

-- The two neighboring Whitehead products with ν² vanish for
-- different reasons. One gives injectivity of E₁₂, the other
-- surjectivity of H₁₂.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import SeventeenDescent using (E₁₂; twelve; thirty-thirteen)
open import SeventeenMarked using (Four)
open import SeventeenElevenMono public using (E₁₁; injective)
import JamesInvariant
import JamesSuspension
import ElevenNuSquare
import TwelveNuSquare
import SixteenMiddle

module Eleven = JamesInvariant.James 9 25 (3 , refl) (2 , refl)
module Ten = JamesSuspension.Next 8 24
E₁₀ = Ten.E
H₁₂ = Eleven.H
A₁₂ = π'Gr 28 (S₊∙ 12)
A₁₁ = π'Gr 27 (S₊∙ 11)
A₁₀ = π'Gr 26 (S₊∙ 10)
step = BijectionIsoToGroupEquiv (bijIso E₁₂ TwelveNuSquare.injective twelve)

twenty-nine-twelve : GroupEquiv Four A₁₂
twenty-nine-twelve = compGroupEquiv thirty-thirteen (invGroupEquiv step)

abstract
  suspends : (v : fst Four) →
    fst E₁₂ (fst (fst twenty-nine-twelve) v) ≡ fst (fst thirty-thirteen) v
  suspends v = secEq (fst step) _

  onto : isSurjective H₁₂
  onto x = Eleven.exact-P x (ElevenNuSquare.zero x)

  ten : isSurjective E₁₀
  ten = Ten.InRange.onto (2 , refl) (1 , refl) SixteenMiddle.whitehead
