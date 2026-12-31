{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenMiddleColumns where

-- The only possible kernel between S¹³ and S¹⁵ is W₁₃ν².
-- Its first factor already vanishes by the earlier Toda calculation.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (bijIso; IsGroupHom; isInKer; isInjective; isSurjective)
open import LowProducts using (module StableRight; ν; ν·ν; module νν)
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
import JamesGap
import JamesInvariant
import JamesSuspension
import ThirteenNuDeath
import TwelveNuSquare
import SeventeenFifteenMono
open ST using (∣_∣₂)
open IsGroupHom

module Twelve = JamesInvariant.James 10 27 (4 , refl) (3 , refl)
module Thirteen = JamesGap.At 11 28 using (module Current; E; mono; onto)
module Fourteen = JamesGap.At 12 29 using (E; injective; onto)
module Fifteen = JamesGap.At 13 30
module J = JamesInvariant.James 13 30 (10 , refl) (9 , refl)
E₁₃ = Thirteen.E
E₁₄ = Fourteen.E
E₁₅ = Fifteen.E
H₁₃ = Twelve.H
H₁₆ = J.H

private
  p = Thirteen.Current.attaching
  e = sixth-stem 17
  module W = JamesSuspension.Next 11 28
  pre = StableRight.precompose 3 23 (νν.right 17) (S₊∙ 13)
  abstract
    mark : isInKer p ∣ νν.left 17 ∘∙ νν.right 17 ∣₂
    mark = cong ∣_∣₂ (sym (∘∙-assoc W.J.W.w (νν.left 17) (νν.right 17)))
      ∙ cong (fst pre) ThirteenNuDeath.vanishes ∙ pres1 (snd pre)

abstract
  zero : (x : π' 31 (S₊∙ 25)) → isInKer p x
  zero x = ℤ/2-elim {A = λ j → fst (fst e) j ≡ x → isInKer p x}
    (λ t → cong (fst p) (sym t ∙ pres1 (snd e)) ∙ pres1 (snd p))
    (λ t → cong (fst p) (sym t ∙ sixth-stem-at-one 17 ∙ sym (ν·ν 17)) ∙ mark)
    (invEq (fst e) x) (secEq (fst e) x)

  thirteen : isInjective E₁₃
  thirteen = Thirteen.mono (6 , refl) (5 , refl) zero

  fourteen : isInjective E₁₄
  fourteen = Fourteen.injective (8 , refl) (7 , refl) (fifth-stem 20)

  fifteen : isInjective E₁₅
  fifteen = Fifteen.injective (10 , refl) (9 , refl) (fourth-stem 23)

  upper : isSurjective H₁₆
  upper x = J.exact-P x (SeventeenFifteenMono.zero x)

  lower : isSurjective H₁₃
  lower x = Twelve.exact-P x (TwelveNuSquare.zero x)

first = BijectionIsoToGroupEquiv (bijIso E₁₃ thirteen
  (Thirteen.onto (7 , refl) (6 , refl) (fifth-stem 18)))
second = BijectionIsoToGroupEquiv (bijIso E₁₄ fourteen
  (Fourteen.onto (9 , refl) (8 , refl) (fourth-stem 21)))
