{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.HomologyNonzeroUnique where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.Homology as HC

private
  nz-one : (x : ℤ/2 .fst) → ¬ (x ≡ fzero) → x ≡ fone
  nz-one = ℤ/2-elim (λ no → Empty.rec (no refl)) (λ _ → refl)

module At (C : HC.ShortComplex ℓ-zero) (f : AbGroupHom (HC.ShortComplex.Middle C) ℤ/2)
  (faithful : (x y : HC.ShortComplex.Middle C .fst) → f .fst x ≡ f .fst y → x ≡ y) where
  private
    module H = HC.Construction C
    at-zero : (z : H.Cycles .fst) → f .fst (z .fst) ≡ fzero → H.class z ≡ H.Hg.0g
    at-zero z p = cong H.class (H.cycle≡ (faithful _ _ (p ∙ sym (IsGroupHom.pres1 (f .snd)))))
      ∙ IsGroupHom.pres1 (H.classHom .snd)
  unique : (x y : H.Homology .fst) → ¬ (x ≡ H.Hg.0g) → ¬ (y ≡ H.Hg.0g) → x ≡ y
  unique = SQ.elimProp2 (λ x y → isPropΠ2 λ _ _ → H.Hg.is-set x y)
    (λ z w nz nw → cong H.class (H.cycle≡ (faithful _ _
      (nz-one _ (λ p → nz (at-zero z p)) ∙ sym (nz-one _ (λ p → nw (at-zero w p)))))))

  zero-on-survivor : {K : AbGroup ℓ-zero} (d : AbGroupHom H.Homology K)
    (x y : H.Homology .fst) → ¬ (y ≡ H.Hg.0g) → d .fst y ≡ AbGroupStr.0g (K .snd)
    → d .fst x ≡ AbGroupStr.0g (K .snd)
  zero-on-survivor {K} d = SQ.elimProp2 (λ x y → isPropΠ2 λ _ _ → Cg.is-set _ _)
    (λ z w nw sw → split z w nw sw _ refl)
    where
    module Cg = AbGroupStr (K .snd)
    split : (z w : H.Cycles .fst) → ¬ (H.class w ≡ H.Hg.0g) → d .fst (H.class w) ≡ Cg.0g
      → (b : ℤ/2 .fst) → f .fst (z .fst) ≡ b → d .fst (H.class z) ≡ Cg.0g
    split z w nw sw = ℤ/2-elim
      (λ p → cong (d .fst) (at-zero z p) ∙ IsGroupHom.pres1 (d .snd))
      (λ p → cong (λ u → d .fst (H.class u)) (H.cycle≡ (faithful _ _
        (p ∙ sym (nz-one _ (λ e → nw (at-zero w e)))))) ∙ sw)
