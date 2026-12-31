{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenUpperCoordinates where

-- The marked stable chart descends uniquely through S¹⁹ and S¹⁸.
-- The intervening free coordinate on S²⁰ is normalized by H = 2.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq; retEq; invEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import NineteenSection using (Model; sphere)
open import NineteenCritical using (double; cancel; first; first-invariant; module W; H)
open import TwentyCoordinates public using (thirty-nine-twenty; positive; normalized; free)
import TwentyCoordinates as C
import NineteenEtaDeath as D
import NineteenEtaSquare as S

A₁₈ = S.A
A₁₉ = S.B
E₁₈ = S.E
E₁₉ = first
stable₁₉ = iterate 37 18 2
stable₁₈ = iterate 36 17 3

abstract
  injective : isInjective stable₁₉
  injective x p = D.injective x (cancel x p)

up₁₉ : GroupEquiv A₁₉ (Stem.G 19 0)
up₁₉ = BijectionIsoToGroupEquiv (bijIso stable₁₉ injective double)

up₁₈ : GroupEquiv A₁₈ (Stem.G 19 0)
up₁₈ = compGroupEquiv S.step up₁₉

thirty-eight-nineteen : GroupEquiv Model A₁₉
thirty-eight-nineteen = compGroupEquiv (sphere 0) (invGroupEquiv up₁₉)

thirty-seven-eighteen : GroupEquiv Model A₁₈
thirty-seven-eighteen = compGroupEquiv thirty-eight-nineteen (invGroupEquiv S.step)

abstract
  eighteen : (x : fst Model) → fst E₁₈ (fst (fst thirty-seven-eighteen) x) ≡
      fst (fst thirty-eight-nineteen) x
  eighteen x = secEq (fst S.step) _

  nineteen : (x : fst Model) → fst E₁₉ (fst (fst thirty-eight-nineteen) x) ≡
      fst (fst thirty-nine-twenty) (pos 0 , x)
  nineteen x = C.unique _ (first-invariant (fst (fst thirty-eight-nineteen) x))
    ∙ cong (fst C.lift) (secEq (fst up₁₉) (fst (fst (sphere 0)) x)) ∙ sym (normalized x)

  twenty : (x : fst Model) → fst W.E (fst (fst thirty-nine-twenty) (pos 0 , x)) ≡
      fst (fst (sphere 0)) x
  twenty x = cong (fst W.E) (normalized x) ∙ C.section _
