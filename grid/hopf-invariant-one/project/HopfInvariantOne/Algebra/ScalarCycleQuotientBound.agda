{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ScalarCycleQuotientBound where

-- If the cycle group injects into F₂, its actual quotient by incoming
-- boundaries has at most one nonzero element. The cycle indicator
-- need not descend through the quotient.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC

module Construction (C : HC.ShortComplex ℓ-zero) where
  module H = HC.Construction C
  module Detected (f : AbGroupHom H.Cycles AC.Scalars)
    (reflects : (x y : H.Cycles .fst) → f .fst x ≡ f .fst y → x ≡ y) where
    private
      zero-class : (x : H.Cycles .fst) → f .fst x ≡ false → H.class x ≡ H.Hg.0g
      zero-class x h = cong H.class (reflects x H.Zg.0g (h ∙ sym (IsGroupHom.pres1 (f .snd)))) ∙ IsGroupHom.pres1 (H.classHom .snd)
      at-cycles : (x y : H.Cycles .fst) (a b : Bool) → f .fst x ≡ a → f .fst y ≡ b →
        ¬ (H.class x ≡ H.Hg.0g) → ¬ (H.class y ≡ H.Hg.0g) → H.class x ≡ H.class y
      at-cycles x y false b fx fy nx ny = Empty.rec (nx (zero-class x fx))
      at-cycles x y true false fx fy nx ny = Empty.rec (ny (zero-class y fy))
      at-cycles x y true true fx fy nx ny = cong H.class (reflects x y (fx ∙ sym fy))
    unique-nonzero : (x y : H.Homology .fst) → ¬ (x ≡ H.Hg.0g) → ¬ (y ≡ H.Hg.0g) → x ≡ y
    unique-nonzero = SQ.elimProp2 (λ x y → isPropΠ (λ _ → isPropΠ (λ _ → H.Hg.is-set x y)))
      (λ x y → at-cycles x y (f .fst x) (f .fst y) refl refl)
  quotient-zero : ((x : H.Cycles .fst) → x ≡ H.Zg.0g) → (c : H.Homology .fst) → c ≡ H.Hg.0g
  quotient-zero h = SQ.elimProp (λ c → H.Hg.is-set c H.Hg.0g) (λ x → cong H.class (h x) ∙ IsGroupHom.pres1 (H.classHom .snd))
