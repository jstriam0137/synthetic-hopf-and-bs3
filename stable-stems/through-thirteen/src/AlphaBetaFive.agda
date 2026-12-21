{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AlphaBetaFive where

-- E₅ introduces no loss on α₁(5)β₁(8).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import StemSeven.DoubleThree using (double; injective)
open import SuspensionComposition using (iterate; module Post; raise)
open import TenthSuspensions using (A)
open import TenthDescent using () renaming (E₅ to Eβ)
open import ThreeByThree using (send; Period)
open import AlphaBetaRise using (first; first-three; marked)
open import AlphaBetaMark using (after)
import ThirdSquare as Mark
import BetaOne as B
import BetaFive as Five
import BetaSeven as Seven
open ST using (∣_∣₂)
open IsGroupHom

open import FiveSuspensionReflection using (module Degree)
open Degree 16 using (E₄; E₅; G; odd)

β₈ = fst (iterate 16 6 1) Seven.β₁
second : fst G
second = fst (π'∘∙Hom 17 (B.α₁ 0)) β₈

private
  module Compare (a : S₊∙ 6 →∙ S₊∙ 3) (e : fst double ∣ a ∣₂ ≡ ∣ B.α₁ 0 ∣₂) where
    abstract
      change : (x : fst (A 8)) →
        fst (π'∘∙Hom 17 (raise 5 2 2 a)) x ≡ fst (π'∘∙Hom 17 (B.α₁ 0)) x
      change = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong (ST.map (_∘∙ g)) e

      compute : (x : fst (A 5)) → Five.Member x → fst E₄ first ≡ second
      compute x m = cong (fst (iterate 15 2 2))
        (marked x m ∙ cong (λ z → fst (after z) x)
          (isInjective→isMono double injective (Mark.raised ∙ sym e)))
        ∙ Post.natural 15 5 2 a 2 (fst Eβ x)
        ∙ change (fst (iterate 15 5 2) (fst Eβ x))
        ∙ cong (λ z → fst (π'∘∙Hom 17 (B.α₁ 0)) (fst (iterate 16 6 1) z)) (Five.image x m)

abstract
  on-first : fst E₄ first ≡ second
  on-first = T.rec2 (ST.squash₂ _ _) (λ { c (x , m) →
    Compare.compute (Mark.Good.a c) (Mark.Good.raised c) x m }) Mark.exists Five.exists

  three : Period 3 G second
  three = subst (Period 3 G) on-first (send {n = 3} E₄ first first-three)

  reflect : isInKer E₅ second → second ≡ 1π' 18
  reflect z = sym on-first ∙ odd 1 first (send {n = 3} E₄ first first-three)
    (cong (fst E₅) on-first ∙ z)

  criterion : isInKer E₅ second ≡ (second ≡ 1π' 18)
  criterion = hPropExt (ST.squash₂ _ _) (ST.squash₂ _ _) reflect
    (λ p → cong (fst E₅) p ∙ pres1 (snd E₅))
