{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenMiddleSuspensions where

-- The marked coordinates from S⁷ through S¹⁰ commute with E.
-- Prove this for every label by reflecting along stabilization.
open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import ThreeByThree using (send)
open import NineteenMiddleBinary using (module S₇; module S₈; module S₉; module S₁₀)
open import NineteenExactAxis using (module M)
open import NineteenExponent using (module P)
open import NineteenOctonionStep using (E₇)
open import NineteenEightLift using (E₈)
open import NineteenNineBoundary using (E₉)

abstract
  from-seven : (i : fst M.C) → fst E₇ (S₇.class i) ≡ S₈.class i
  from-seven i = cong fst (isInjective→isMono S₈.Reader.h S₈.Reader.mono
    {fst E₇ (S₇.class i) , send {n = 8} E₇ _ (snd (fst (fst S₇.chart) i))}
    {fst (fst S₈.chart) i}
    (cong (fst P.binary) (S₇.stable i ∙ sym (S₈.stable i))))

  from-eight : (i : fst M.C) → fst E₈ (S₈.class i) ≡ S₉.class i
  from-eight i = cong fst (isInjective→isMono S₉.Reader.h S₉.Reader.mono
    {fst E₈ (S₈.class i) , send {n = 8} E₈ _ (snd (fst (fst S₈.chart) i))}
    {fst (fst S₉.chart) i}
    (cong (fst P.binary) (S₈.stable i ∙ sym (S₉.stable i))))

  from-nine : (i : fst M.C) → fst E₉ (S₉.class i) ≡ S₁₀.class i
  from-nine i = cong fst (isInjective→isMono S₁₀.Reader.h S₁₀.Reader.mono
    {fst E₉ (S₉.class i) , send {n = 8} E₉ _ (snd (fst (fst S₉.chart) i))}
    {fst (fst S₁₀.chart) i}
    (cong (fst P.binary) (S₉.stable i ∙ sym (S₁₀.stable i))))
