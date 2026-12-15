{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddKernel where

-- An odd multiple desuspending to π₁₀(S²) is killed by 15. On
-- eight-torsion this first kills the multiple, then the class itself.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Cyclic120 using (module Chart)
import StemSeven.TorsionTransfer as Transfer
open import UnstableClient using (ten-two)
open import LowDescent using (module Four)
open Four using (A₃)
open import EightDescent using (A₉)
open import SuspensionImage using (module Descent)
open Descent using (sixfold)

A₂ = π'Gr 9 (S₊∙ 2)
E₂ : GroupHom A₂ A₃
E₂ = suspMapπ'Hom {A = S₊∙ 2} 9

odd : ℕ → ℕ
odd k = suc (k + k)

OddLift : fst A₃ → Type₀
OddLift x = PT.∥ Σ[ k ∈ ℕ ] isInIm E₂ (pos (odd k) ℤ[ A₃ ]· x) ∥₁

Eight : fst A₃ → Type₀
Eight x = pos 8 ℤ[ A₉ ]· fst sixfold x ≡ 1π' 17

module Arithmetic (G : Group₀) where
  private module P = GroupStr (snd G)

  abstract
    scale : (x : fst G) (m : ℕ) → pos 8 ℤ[ G ]· x ≡ P.1g →
      pos 8 ℤ[ G ]· (pos m ℤ[ G ]· x) ≡ P.1g
    scale x m p = sym (multiply G x 8 m)
      ∙ cong (λ n → pos n ℤ[ G ]· x) (·-comm 8 m)
      ∙ multiply G x m 8 ∙ cong (pos m ℤ[ G ]·_) p ∙ rUnitℤ· G (pos m)

    cancel : (x : fst G) (k : ℕ) → pos 8 ℤ[ G ]· x ≡ P.1g →
      pos (odd k) ℤ[ G ]· x ≡ P.1g → x ≡ P.1g
    cancel x k p q = sym (snd (Transfer.eight k) G x
      (cong (λ n → pos (suc (k + n)) ℤ[ G ]· x) (+-zero k) ∙ q))
      ∙ cong (pos i ℤ[ G ]·_) p ∙ rUnitℤ· G (pos i)
      where
      i : ℕ
      i = fst (Transfer.eight k)

abstract
  kill : (x : fst A₃) → Eight x → OddLift x → isInKer sixfold x
  kill x p = PT.rec (ST.squash₂ _ _) λ { (k , preimage) →
    PT.rec (ST.squash₂ _ _) (λ { (z , e) → finish k z e }) preimage }
    where
    module A = Arithmetic A₉
    y : fst A₉
    y = fst sixfold x

    finish : (k : ℕ) (z : fst A₂) → fst E₂ z ≡ pos (odd k) ℤ[ A₃ ]· x →
      y ≡ 1π' 17
    finish k z e = A.cancel y k p (A.cancel (pos (odd k) ℤ[ A₉ ]· y) 7
      (A.scale y (odd k) p)
      (cong (pos 15 ℤ[ A₉ ]·_) (sym (homPresℤ· sixfold x (pos (odd k))))
      ∙ sym (homPresℤ· sixfold (pos (odd k) ℤ[ A₃ ]· x) (pos 15))
      ∙ cong (fst sixfold)
        (cong (pos 15 ℤ[ A₃ ]·_) (sym e) ∙ sym (homPresℤ· E₂ z (pos 15))
        ∙ cong (fst E₂) (Chart.period 14 A₂ ten-two z) ∙ IsGroupHom.pres1 (snd E₂))
      ∙ IsGroupHom.pres1 (snd sixfold)))
