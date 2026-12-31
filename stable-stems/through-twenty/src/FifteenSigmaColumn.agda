{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSigmaColumn where

-- Both σ₉ multiples of the eighth stem vanish after stabilization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Range using (module Stem)
open import BS3OctonionicProjection using (projection)
open import SuspensionComposition using (iterate; module Post)
open import SpectrumCharts using (from-base)
open import FifteenOctonionCoordinates using (put₉)
open import FifteenSevenLower using (A)
open import FifteenNineDescent using (q)
import EightColumnMaps
import EighthClassification as E
import FifteenSigma as S
import FifteenEtaSquare as T
open IsGroupHom

up = iterate 25 10 6
private
  f = compGroupHom (GroupEquiv→GroupHom (E.eighth-stem 5))
    (compGroupHom put₉ (compGroupHom q up))
  zero : GroupHom E.Klein (Stem.G 15 0)
  zero = (λ _ → 1π' 32) , makeIsGroupHom (λ _ _ →
    sym (GroupStr.·IdL (snd (Stem.G 15 0)) _))
  module X = GroupStr (snd (Stem.G 15 0))
  g = GroupEquiv→GroupHom (from-base 15 0)
  mono : isInjective g
  mono x p = sym (retEq (fst (from-base 15 0)) x) ∙ cong (invEq (fst (from-base 15 0)))
    (p ∙ sym (pres1 (snd g))) ∙ retEq (fst (from-base 15 0)) X.1g
  abstract
    first : fst f E.e₁ ≡ X.1g
    first = mono _ (cong (fst g)
      (Post.natural 22 14 7 projection 9 (fst (fst (E.eighth-stem 5)) E.e₁)
       ∙ cong (fst (compGroupHom (iterate 17 9 14) S.post)) E.first)
      ∙ sym (S.evaluate E.ν̄) ∙ S.sigma-bar)

    second : fst f E.e₂ ≡ X.1g
    second = mono _ (cong (fst g)
      (Post.natural 22 14 7 projection 9 (fst (fst (E.eighth-stem 5)) E.e₂)
       ∙ cong (fst (compGroupHom (iterate 17 9 14) S.post)) E.second)
      ∙ sym (S.evaluate E.ση) ∙ T.sigma-left)

abstract
  killed : isInjective up → (a : fst A) → isInKer q (fst put₉ a)
  killed injective a = injective _ (cong (fst (compGroupHom put₉ (compGroupHom q up)))
    (sym (secEq (fst (E.eighth-stem 5)) a)) ∙ EightColumnMaps.At.agree f zero first second
    (invEq (fst (E.eighth-stem 5)) a))
