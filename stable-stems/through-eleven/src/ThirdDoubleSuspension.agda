{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdDoubleSuspension where

-- E² on π₁₃(S³) has 2-primary kernel by the third James cell and the
-- rim comparison. A class of order two in that kernel would be a
-- fourth multiple, impossible by the exponent bound on π₁₃(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (·-comm)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import QuaternionicImage using (D; G; E₃; E₄)
open import TenthSuspensions using (A)
open import ThreeByThree using (Period; send)
import OddFourthReduction
open OddFourthReduction.Coordinates using (bottom; tail)
open import RimInjection using (enter; kernel)
import ThirdCellTest as Test
import MixedJames as M
import FourthInjection
import ThirdAction
import ThirdExponent
import JamesOddLower

double = compGroupHom E₃ E₄

private
  open IsGroupHom
  module H = GroupStr (snd D)
  module C = Test.Sign.C

  abstract
    stage : (x : fst D) → isInKer double x → Period 16 M.A (M.written x)
    stage x p = T.rec (S.squash₂ _ _) (λ { (v , e) →
      let k = C.coefficient v
      in multiply M.A (M.written x) 8 2
        ∙ cong (pos 8 ℤ[ M.A ]·_) (sym e ∙ cong (fst M.attach) (C.expand v)
          ∙ homPresℤ· M.attach _ (pos k))
        ∙ sym (multiply M.A Test.Sign.u 8 k)
        ∙ cong (λ j → pos j ℤ[ M.A ]· Test.Sign.u) (·-comm 8 k)
        ∙ multiply M.A Test.Sign.u k 8
        ∙ cong (pos k ℤ[ M.A ]·_) ThirdAction.vanishing ∙ rUnitℤ· M.A (pos k) })
      (M.doubled x p)

    binary : (x : fst D) → isInKer double x → Period 128 D x
    binary x p = multiply D x 8 16 ∙ cong (pos 8 ℤ[ D ]·_) (sym (cong snd (tail y)))
      ∙ send {n = 8} bottom _ (kernel (fst E₃ y) (cong fst (tail y))
        (cong (fst enter) (homPresℤ· E₃ x (pos 16))
          ∙ homPresℤ· enter (fst E₃ x) (pos 16) ∙ stage x p))
      where
      y : fst D
      y = pos 16 ℤ[ D ]· x

    involution : (x : fst D) → isInKer double x → Period 2 D x → x ≡ H.1g
    involution x p q = T.rec (S.squash₂ _ _) (λ { (y , e) →
        sym e ∙ ThirdExponent.four 3 y
          (multiply D y 2 4 ∙ cong (pos 2 ℤ[ D ]·_) e ∙ q) })
      (FourthInjection.divisible x q p)

abstract
  injective : (x : fst D) → isInKer double x → x ≡ H.1g
  injective x p = involution x p (involution _
    (homPresℤ· double x (pos 2) ∙ cong (pos 2 ℤ[ A 5 ]·_) p ∙ rUnitℤ· (A 5) (pos 2))
    (sym (multiply D x 2 2) ∙ ThirdExponent.four 7 x (binary x p)))

  -- Every bottom class in the odd summand dies on S⁷.
  twelve : (x : fst D) → Period 12 D x
  twelve x = multiply D x 4 3 ∙ ThirdExponent.four 3 _
    (sym (multiply D x 8 3) ∙ injective _ (homPresℤ· double x (pos 24)
      ∙ multiply (A 5) (fst double x) 3 8 ∙ JamesOddLower.triple-kernel _
        (JamesOddLower.bottom _ T.∣ pos 8 ℤ[ G ]· fst E₃ x , homPresℤ· E₄ _ (pos 8) ∣₁)))
