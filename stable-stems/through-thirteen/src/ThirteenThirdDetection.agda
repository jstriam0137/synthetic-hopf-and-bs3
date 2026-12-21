{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenThirdDetection where

-- A class missed by the James bit is detected by stabilization.
-- At each comparison a power-of-two multiple lies in the preceding
-- kernel. We cancel the powers one stage at a time.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _^_)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import PointedJamesReadout using (james; comparison)
open import FourthReflection using (D; E₃; E₄; enter)
open import FiveSuspensionReflection using (module Degree)
open Degree 16 using (E₅)
open import TwoValueRetraction using (C₂)
import ThirteenJamesBit as J
import ThirteenJamesTorsionTest as Test
import ThirteenRimPower as Rim
import FourthReflectionPower as Reflect
import ThirteenFive as High
open IsGroupHom

rise = compGroupHom (compGroupHom E₃ E₄) High.stabilize
private
  module X = GroupStr (snd D)
  j = compGroupHom E₃ enter
  e = compGroupHom E₃ E₄

  abstract
    involution : (x : fst D) → isInKer J.read x → Period 2 D x → x ≡ 1π' 16
    involution x b t = T.rec (S.squash₂ _ _) (λ p → Test.At.detect james p x t
      (cong (fst J.H) (sym (sym (X.·IdR _) ∙ snd (inverse 2 63 1 31 refl) D x t))
        ∙ J.evaluation x ∙ cong (fst J.Bit.line) b ∙ pres1 (snd J.Bit.line))) comparison

    cancel : (k : ℕ) (x : fst D) → isInKer J.read x → Period (2 ^ k) D x → x ≡ 1π' 16
    cancel zero x b t = sym (X.·IdR x) ∙ t
    cancel (suc k) x b t = cancel k x b (involution _
      (homPresℤ· J.read x (pos (2 ^ k)) ∙ cong (pos (2 ^ k) ℤ[ C₂ ]·_) b ∙ rUnitℤ· C₂ (pos (2 ^ k)))
      (sym (multiply D x 2 (2 ^ k)) ∙ t))

    reduce : {V : Group₀} (f : GroupHom D V)
      (detect : (x : fst D) → isInKer J.read x → isInKer f x → x ≡ 1π' 16)
      (k : ℕ) (x : fst D) → isInKer J.read x → Period (2 ^ k) V (fst f x) → x ≡ 1π' 16
    reduce f detect k x b t = cancel k x b (detect _
      (homPresℤ· J.read x (pos (2 ^ k)) ∙ cong (pos (2 ^ k) ℤ[ C₂ ]·_) b ∙ rUnitℤ· C₂ (pos (2 ^ k)))
      (homPresℤ· f x (pos (2 ^ k)) ∙ t))

    low : (x : fst D) → isInKer J.read x → isInKer j x → x ≡ 1π' 16
    low x b z = cancel 3 x b (cancel 5 _
      (homPresℤ· J.read x (pos 8) ∙ cong (pos 8 ℤ[ C₂ ]·_) b ∙ rUnitℤ· C₂ (pos 8)) (Rim.period x z))

    middle : (x : fst D) → isInKer J.read x → isInKer e x → x ≡ 1π' 16
    middle x b z = reduce j low 4 x b (Reflect.reflect x z)

    high : (x : fst D) → isInKer rise x → Period 8 High.A (fst e x)
    high x z = multiply High.A (fst e x) 2 4
      ∙ cong (pos 2 ℤ[ High.A ]·_) (sym (homPresℤ· E₄ (fst E₃ x) (pos 4)))
      ∙ Degree.kernel 16 (pos 4 ℤ[ FourthReflection.G ]· fst E₃ x) (homPresℤ· (compGroupHom E₄ E₅) (fst E₃ x) (pos 4)
        ∙ High.kernel (fst E₅ (fst e x)) z)

abstract
  detect : (x : fst D) → isInKer J.read x → isInKer rise x → x ≡ 1π' 16
  detect x b z = reduce e middle 3 x b (high x z)
