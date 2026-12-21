{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleJointPeriod where

-- The two independent estimates on evaluation in Cν have greatest
-- common divisor 128. No splitting or finite generation is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import NuConeExact using (Cone; bottom)
import CircleStableImage as Source
import CircleFourth as Four
import CircleInversionPeriod
import CirclePostImage

abstract
  low : (x : fst Source.G) → pos 128 ℤ[ Cone ]· fst Four.low x ≡ 1π' 28
  low x = sym (snd (inverse 9 2 5 1 refl) Cone y
      (sym (multiply Cone (fst Four.low x) 9 128)
        ∙ sym (homPresℤ· bottom (fst Source.E x) (pos 1152))
        ∙ cong (fst bottom) (CirclePostImage.exponent x) ∙ IsGroupHom.pres1 (snd bottom)))
    ∙ cong (pos 5 ℤ[ Cone ]·_) (sym (multiply Cone (fst Four.low x) 2 128) ∙ CircleInversionPeriod.low x)
    ∙ rUnitℤ· Cone (pos 5)
    where
    y : fst Cone
    y = pos 128 ℤ[ Cone ]· fst Four.low x

  fourth : (x : fst Four.G) → pos 128 ℤ[ Cone ]· fst Four.test x ≡ 1π' 28
  fourth x = cong (pos 128 ℤ[ Cone ]·_) (Four.compare x) ∙ low (Four.project x)
