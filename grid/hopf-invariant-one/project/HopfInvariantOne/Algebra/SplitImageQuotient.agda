{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.SplitImageQuotient where

-- A split additive decomposition identifies an actual image quotient
-- with its complementary summand. Both inverse maps are constructed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.QuotientImage as QI

module Construction {ℓ} (L M N : AbGroup ℓ)
  (include : AbGroupHom L M) (project : AbGroupHom M N) (section : AbGroupHom N M)
  (remainder : M .fst → L .fst)
  (annihilates : (x : L .fst) → project .fst (include .fst x) ≡ AbGroupStr.0g (N .snd))
  (section-law : (y : N .fst) → project .fst (section .fst y) ≡ y)
  (decomposition : (x : M .fst)
    → include .fst (remainder x) ≡ AbGroupStr._-_ (M .snd) x (section .fst (project .fst x))) where
  module Quotient = QI.ImageQuotient L M include
  module Mg = AbGroupStr (M .snd)
  module Ng = AbGroupStr (N .snd)

  private
    project-minus : (x y : M .fst)
      → project .fst (x Mg.- y) ≡ project .fst x Ng.- project .fst y
    project-minus x y = IsGroupHom.pres· (project .snd) x (Mg.- y)
      ∙ cong (Ng._+_ (project .fst x)) (IsGroupHom.presinv (project .snd) y)

    difference-add-back : (a b : N .fst) → (a Ng.- b) Ng.+ b ≡ a
    difference-add-back a b = sym (Ng.+Assoc a (Ng.- b) b)
      ∙ cong (Ng._+_ a) (Ng.+InvL b) ∙ Ng.+IdR a

    preserves-relation : (x y : M .fst) → Quotient.Relation x y → project .fst x ≡ project .fst y
    preserves-relation x y = PT.rec (Ng.is-set _ _) λ { (z , witness) →
      sym (difference-add-back (project .fst x) (project .fst y))
      ∙ cong (Ng._+ project .fst y)
          (sym (project-minus x y) ∙ cong (project .fst) (sym witness) ∙ annihilates z)
      ∙ Ng.+IdL (project .fst y) }

  quotientProject : Quotient.Quotient .fst → N .fst
  quotientProject = SQ.rec Ng.is-set (project .fst) preserves-relation

  quotientProject-additive : (x y : Quotient.Quotient .fst)
    → quotientProject (x Quotient.Qg.+ y) ≡ quotientProject x Ng.+ quotientProject y
  quotientProject-additive = SQ.elimProp2 (λ _ _ → Ng.is-set _ _)
    (IsGroupHom.pres· (project .snd))

  quotientProjectHom : AbGroupHom Quotient.Quotient N
  quotientProjectHom = quotientProject , makeIsGroupHom quotientProject-additive

  quotientSection : AbGroupHom N Quotient.Quotient
  quotientSection = compGroupHom section Quotient.classHom

  project-section : (y : N .fst) → quotientProject (quotientSection .fst y) ≡ y
  project-section = section-law

  section-project : (x : Quotient.Quotient .fst) → quotientSection .fst (quotientProject x) ≡ x
  section-project = SQ.elimProp (λ _ → Quotient.Qg.is-set _ _)
    (λ x → sym (SQ.eq/ x (section .fst (project .fst x)) PT.∣ remainder x , decomposition x ∣₁))

  equivalence : AbGroupEquiv Quotient.Quotient N
  equivalence = isoToEquiv (iso quotientProject (quotientSection .fst) project-section section-project) ,
    quotientProjectHom .snd
