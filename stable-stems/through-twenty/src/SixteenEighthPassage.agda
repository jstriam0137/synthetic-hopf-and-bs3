{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenEighthPassage where

-- The suspension π₂₄(S⁸) → π₂₅(S⁹) is onto. Its kernel is precisely
-- the Whitehead image of π₂₄(S¹⁵), a group of order eight.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (invIso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import EighthClassification using (eighth-stem)
open import EightLetterComparison using (extension)
open import EightLetterExact public using (A₈; A₉; E₈; P₈)
open import EightLetterExact using (U; Z; P; E; module Given)
open import FifteenNinth using (correction)
open import FifteenSevenLower using (back)
open import FifteenSevenRetraction using (section)
import EightLetterPassage
import NineKernel
open IsGroupHom

private
  module A = Given (Chart.period 1 _ (first 19)) (Chart.period 1 _ (second-stem 18)) using (module On)
  code = isoToEquiv (invIso (Iso-Fin×Fin-Fin· {2} {2}))
  axis : Fin 4 ≃ fst U
  axis = compEquiv code (fst (eighth-stem 5))

  abstract
    small : Bound 4 (fst Z)
    small = equivalence-bound (compEquiv code (fst (eighth-stem 7))) (fin-bound 4)

    mono : isInjective P
    mono x t = T.rec (S.squash₂ _ _) (λ { (r , s) →
      let f = compGroupHom back r in sym (s x) ∙ cong (fst f) t ∙ pres1 (snd f) }) section

abstract
  onto : isSurjective E₈
  onto y = T.rec T.squash₁ (λ { (h , p) →
    A.On.At.From.onto h p (correction h p) (snd (fst (EightLetterPassage.Over.bridge h p)))
      axis small mono (NineKernel.James.Degree.killed 6 21) y }) extension

  kernel : (x : fst A₈) → isInKer E₈ x → isInIm P₈ x
  kernel x t = T.rec T.squash₁ (λ { (h , p) → A.On.At.kernel h p (correction h p) x t }) extension

  killed : (x : fst (Stem.G 9 4)) → isInKer E₈ (fst P₈ x)
  killed = NineKernel.James.Degree.killed 6 22
