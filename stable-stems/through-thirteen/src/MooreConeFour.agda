{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreConeFour where

-- Compare the two Moore sources in [M(k,17), Cη₁₀]. The degree-two
-- collapse erases 2Vν. Degree four retains it, and singles out precisely
-- the line ⟨ση⟩ in the eighth sphere stem as the invisible part.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.SixthRange using (module At)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ConeMarked using (Cη₁₀)
open import StemEight using (q₊; ση; ν̄; comparison)
open import EighthStem using (module Cone; same-kernel; i₊; four-Vν)
open import EighthClassification using (cone)
open import Epsilon using (ε; detect)
import ConeTestEta as Test
import LowMoore

C = π'Gr 17 Cη₁₀
G = π'Gr 17 (S₊∙ 10)

private
  module A = GroupStr (snd C)

abstract
  four : (x : fst C) → pos 4 ℤ[ C ]· x ≡ 1π' 18
  four x = multiply C x 2 2 ∙ Sum.rec
    (λ p → cong (pos 2 ℤ[ C ]·_) p ∙ rUnitℤ· C (pos 2))
    (λ p → cong (pos 2 ℤ[ C ]·_) p ∙ sym (multiply C Cone.Vν 2 2) ∙ four-Vν)
    (cone (pos 2 ℤ[ C ]· x) (homPresℤ· q₊ x (pos 2) ∙ At.exponent-two 4 _))

module Two = LowMoore.Space 16 2
module Four = LowMoore.Space 16 4
module B₂ = Two.Into Cη₁₀
module B₄ = Four.Into Cη₁₀

abstract
  erased : B₂.Null (fst i₊ ε)
  erased = B₂.killed (fst i₊ ε) T.∣ Cone.Vν , sym detect ∣₁

  reflects : (x : fst C) → B₄.Null x → x ≡ A.1g
  reflects x h = T.rec (A.is-set _ _) (λ { (v , e) → sym e ∙ four v }) (B₄.divisible x h)

  retained : ¬ B₄.Null (fst i₊ ε)
  retained p = Cone.double-nonzero (sym detect ∙ reflects _ p)

  nubar : ¬ B₄.Null (fst i₊ ν̄)
  nubar p = Cone.double-nonzero (sym comparison ∙ reflects _ p)

  kernel : (x : fst G) → B₄.Null (fst i₊ x) ≡ Test.Null x
  kernel x = hPropExt (ST.squash₂ _ _) (ST.squash₂ _ _)
    (λ p → fst (same-kernel x) (reflects _ p))
    (λ p → B₄.killed (fst i₊ x)
      T.∣ A.1g , four _ ∙ sym (invEq (same-kernel x) p) ∣₁)

  cases : (x : fst G) → B₄.Null (fst i₊ x) → (x ≡ 1π' 18) ⊎ (x ≡ ση)
  cases x p = Test.null→cases x (transport (kernel x) p)
