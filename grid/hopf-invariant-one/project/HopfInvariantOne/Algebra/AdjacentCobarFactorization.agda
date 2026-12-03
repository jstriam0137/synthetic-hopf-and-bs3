{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.AdjacentCobarFactorization where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.CommRing
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorConcatenation as Cat

private
  compose : ∀ {a b c} (f : F.Fin a → F.Fin b) (g : F.Fin b → F.Fin c) (h : F.Fin a → F.Fin c)
    → (∀ i → g (f i) ≡ h i) → ∀ z → M.renameSlots g .fst (M.renameSlots f .fst z) ≡ M.renameSlots h .fst z
  compose {a} {b} {c} f g h eq = Cat.hom-agreement (M.renameSlots g ∘cr M.renameSlots f) (M.renameSlots h) λ i k →
    cong (M.renameSlots g .fst) (Cat.Renaming.ξ-image f i k) ∙ Cat.Renaming.ξ-image g (f i) k
      ∙ cong (λ j → M.Slots.ξ (F.Fin c) j k) (eq i) ∙ sym (Cat.Renaming.ξ-image h i k)

module At (n : ℕ) where
  module R = CommRingStr (Full.C (suc (suc n)) .snd)
  private
    first = compose (Cat.left 1 1) (Cat.left 2 n) (Cat.left 1 (suc n)) (λ { F.zero → refl })
    second₁ = compose (Cat.right 1 1) (Cat.left 2 n) (λ (_ : F.Fin 1) → F.one) (λ { F.zero → refl })
    second₂ = compose (Cat.left 1 n) (Cat.right 1 (suc n)) (λ (_ : F.Fin 1) → F.one) (λ { F.zero → refl })
    third = compose (Cat.right 1 n) (Cat.right 1 (suc n)) (Cat.right 2 n) (λ _ → refl)
  associate : (a b : Full.C 1 .fst) (c : Full.C n .fst) → Cat.concatenate 2 n (Cat.concatenate 1 1 a b) c
    ≡ Cat.concatenate 1 (suc n) a (Cat.concatenate 1 n b c)
  associate a b c = cong (R._· Cat.rightHom 2 n .fst c)
    (IsCommRingHom.pres· (Cat.leftHom 2 n .snd) _ _ ∙ cong₂ R._·_ (first a) (second₁ b ∙ sym (second₂ b)))
    ∙ sym (R.·Assoc _ _ _) ∙ cong (Cat.leftHom 1 (suc n) .fst a R.·_)
      (cong (Cat.rightHom 1 (suc n) .fst (Cat.leftHom 1 n .fst b) R.·_) (sym (third c)) ∙ sym (IsCommRingHom.pres· (Cat.rightHom 1 (suc n) .snd) _ _))
  align : (a : Full.C 1 .fst) (b : Full.C (suc n) .fst) →
    Cat.concatenateRightSuc 1 n a b ≡ Cat.concatenate 1 (suc n) a b
  align a b = cong₂ R._·_ (l a) (r b)
    where
    l : ∀ z → Cat.left₊Hom 1 n .fst z ≡ Cat.leftHom 1 (suc n) .fst z
    l = Cat.hom-agreement (Cat.left₊Hom 1 n) (Cat.leftHom 1 (suc n)) λ { F.zero k →
      Cat.Renaming.ξ-image (Cat.left₊ 1 n) F.zero k ∙ sym (Cat.Renaming.ξ-image (Cat.left 1 (suc n)) F.zero k) }
    r : ∀ z → Cat.right₊Hom 1 n .fst z ≡ Cat.rightHom 1 (suc n) .fst z
    r = Cat.hom-agreement (Cat.right₊Hom 1 n) (Cat.rightHom 1 (suc n)) λ i k →
      Cat.Renaming.ξ-image (Cat.right₊ 1 n) i k ∙ sym (Cat.Renaming.ξ-image (Cat.right 1 (suc n)) i k)
