{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaProductsExact where

-- The two product calculations used for the outer indeterminacy.
-- Each surjection is witnessed by the marked square in its target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isSurjective)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import LowProducts using (η; η²; η·η; ν; ν·ν; module ηη; module νν)
open import SecondStem using (second-stem; second-stem-at-one)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import SuspensionComposition using (raise)
open import EpsilonNu using (ν₂₆; product)
open import EpsilonBracket using (Representative)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import IndexedSuspension using (pack; same) renaming (raise to step)
open import StableStems.Range using (module Stem)
import EtaSuspensionMarks as M
open IsGroupHom

private
  abstract
    onto : {A B : Group₀} (h : GroupHom A B) (e : GroupEquiv (ℤGroup/ 2) B)
      (a : fst A) → fst h a ≡ fst (fst e) (1 , tt) → isSurjective h
    onto {A} h e a p x = subst (isInIm h) (secEq (fst e) x)
      (ℤ/2-elim {A = λ b → isInIm h (fst (fst e) b)}
        T.∣ GroupStr.1g (snd A) , pres1 (snd h) ∙ sym (pres1 (snd e)) ∣₁
        T.∣ a , p ∣₁ (invEq (fst e) x))

  -- Compare the arithmetic presentations of the suspension indices
  -- without normalizing the iterated suspended maps.
  opaque
    left : (k : ℕ) → pack (k + 10) (suc (k + 6)) (νν.left k) ≡
      pack (suc (k + 9)) (suc (k + 6)) (raise 9 6 (suc k) (ν 2))
    left zero = refl
    left (suc k) = cong step (left k)

    eta-mark : fst (fst (second-stem 25)) (1 , tt) ≡ ∣ η 26 ∘∙ ηη.right 25 ∣₂
    eta-mark = second-stem-at-one 25
      ∙ cong ∣_∣₂ (same 30 28 (η² 25) (Stem.suspend 2 (η² 0) 25) (M.square 25))
      ∙ sym (η·η 25)
      ∙ cong ∣_∣₂ (cong (_∘∙ ηη.right 25) (same 29 28 (ηη.left 25) (η 26) (M.left 25)))

    nu-mark : fst (fst (sixth-stem 18)) (1 , tt) ≡ ∣ ν₂₆ ∘∙ νν.right 18 ∣₂
    nu-mark = sixth-stem-at-one 18 ∙ sym (ν·ν 18)
      ∙ cong ∣_∣₂ (cong (_∘∙ νν.right 18) (same 28 25 (νν.left 18) ν₂₆ (left 18)))

abstract
  eta-onto : isSurjective (π'∘∙Hom 30 (η 26))
  eta-onto = onto (π'∘∙Hom 30 (η 26)) (second-stem 25) ∣ ηη.right 25 ∣₂ (sym eta-mark)

  nu-onto : isSurjective (π'∘∙Hom 31 ν₂₆)
  nu-onto = onto (π'∘∙Hom 31 ν₂₆) (sixth-stem 18) ∣ νν.right 18 ∣₂ (sym nu-mark)

  epsilon-zero : (w : Representative) (u : S₊∙ 32 →∙ S₊∙ 26) →
    ∣ raise 17 9 8 (fst w) ∘∙ u ∣₂ ≡ 1π' 32
  epsilon-zero w u = T.rec (S.squash₂ _ _) (λ { (v , t) →
    cong (fst (π'∘∙Hom 31 e)) (sym t) ∙ kills v }) (nu-onto ∣ u ∣₂)
    where
    e : S₊∙ 26 →∙ S₊∙ 18
    e = raise 17 9 8 (fst w)
    kills : (x : π' 32 (S₊∙ 29)) →
      fst (π'∘∙Hom 31 e) (fst (π'∘∙Hom 31 ν₂₆) x) ≡ 1π' 32
    kills = S.elim (λ _ → S.isSetPathImplicit) λ g →
      cong ∣_∣₂ (sym (∘∙-assoc e ν₂₆ g))
      ∙ cong (S.map (_∘∙ g)) (product (fst w) (snd w))
      ∙ cong ∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))
