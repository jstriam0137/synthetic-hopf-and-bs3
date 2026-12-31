{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenNineSize where

-- The two summands in the octonionic splitting already have exponent
-- two. The lower bound needs just the injectivity test on S⁵.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (invEq; retEq; compEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; compIso; idIso; isoToEquiv)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (prodIso)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Morphisms using (isInjective; GroupEquiv)
open import StableStems.Range using (module Stem)
open import ChosenCharts using (C; _⊕_)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import PeriodCharts using (period; along; both)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import SixteenEightChart using (K; P; Q)
open import SixteenEighthPassage using (A₈; A₉; E₈; P₈; kernel; onto; killed)
open import SixteenSixExact using (E₅)
open import SixteenSixExponent using (A₇)
import SixteenFromFive as Low
import NineClassification
import OctonionicSplitting as Oct
import QuotientLowerBound
import FiniteQuotientFamily
open import FiniteKernelLift using (Family)

private
  U = Stem.G 9 4
  module M = QuotientLowerBound.Along P₈ E₈ kernel

  cube : Iso (Fin 8) (fst P)
  cube = compIso (invIso (Iso-Fin×Fin-Fin· {2} {4}))
    (prodIso idIso (invIso (Iso-Fin×Fin-Fin· {2} {2})))

  four : Iso (Fin 16) (fst Q)
  four = compIso (invIso (Iso-Fin×Fin-Fin· {2} {8})) (prodIso idIso cube)

  all : Iso (Fin 128) (fst (P ⊕ Q))
  all = compIso (invIso (Iso-Fin×Fin-Fin· {8} {16})) (prodIso cube four)

  abstract
    small : Bound 8 (fst U)
    small = T.rec (isPropBound 8 (fst U)) (λ e →
      equivalence-bound (compEquiv (isoToEquiv cube) (fst e)) (fin-bound 8))
      (NineClassification.classified 4)

    top : Killed 2 U
    top x = T.rec (S.squash₂ _ _) (λ e → along 2 e
      (both {C 2} {K} 2 (period 1 1) (both {C 2} {C 2} 2 (period 1 1) (period 1 1))) x)
      (NineClassification.classified 4)

    previous : Killed 2 A₈
    previous = along 2 (Oct.splitting 22) (both {U} {A₇} 2 top Low.exponent)

abstract
  ninth-exponent : Killed 2 (Stem.G 9 4)
  ninth-exponent = top

  eighth-exponent : Killed 2 A₈
  eighth-exponent = previous

  exponent : (x : fst A₉) → Period 2 A₉ x
  exponent x = T.rec (S.squash₂ _ _) (λ { (v , t) →
    subst (Period 2 A₉) t (send {n = 2} E₈ v (previous v)) }) (onto x)

  lower : isInjective E₅ → ¬ Bound 15 (fst A₉)
  lower mono b = T.rec Empty.isProp⊥ (λ d →
    let e = compEquiv (isoToEquiv all) (fst d)
    in M.lower 128 15 8 (7 , refl) small (fst e)
      (λ {a} {z} t → sym (retEq e a) ∙ cong (invEq e) t ∙ retEq e z) b)
    (Low.Given.twenty-four-eight mono)

-- The family is chosen relative to the two enumerations. No claim
-- that the resulting ordering is intrinsic to the group is needed.
module Charts (e : GroupEquiv P U) (d : GroupEquiv (P ⊕ Q) A₈) where
  private
    module F = FiniteQuotientFamily.Quotient P₈ E₈ onto killed kernel 8 128
      (compEquiv (isoToEquiv cube) (fst e)) (compEquiv (isoToEquiv all) (fst d))

  family : isInjective E₅ → Family 16 (fst A₉)
  family mono = F.family 15 (lower mono)

abstract
  positive : isInjective E₅ → T.∥ Family 16 (fst A₉) ∥₁
  positive mono = T.map2 (λ e d → Charts.family e d mono)
    (NineClassification.classified 4) (Low.Given.twenty-four-eight mono)
