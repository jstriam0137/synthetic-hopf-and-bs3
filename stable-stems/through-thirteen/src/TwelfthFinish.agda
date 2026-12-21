{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthFinish where

-- The two columns of the James fibre cover every sixteenth multiple.
-- Their images in π₁₆(S⁴) have exponent dividing eight. Projecting
-- back to the suspended summand controls the original James kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import UnstableClient using (quaternionic)
open import TwelfthFourthTest using (A)
open import TwelfthQuaternionicTest using (E₃; post)
open import TwelfthBinary using (D)
open import TwelfthThreePeriod using (bottom)
open import TwelfthIntegralBottom using (Condition; enter; to-apex)
import RimSphere as R
import RimColumns
import JamesPair
import CrossBound

private
  open IsGroupHom
  module M = R.M
  module Pair = JamesPair.At M.rim M.rim-connected
  module G = GroupStr (snd A)
  Hypothesis = Exponent 16 (π'Gr 15 R.Q)
  projection : M.Q.fib →∙ S₊∙ 4
  projection = fst , refl
  p = M.Q.fib→A 15

  abstract
    triangle : (h : JamesPair.W →∙ M.Q.fib) (z : π' 16 JamesPair.W) →
      fst p (fst (π'∘∙Hom 15 h) z) ≡ fst (π'∘∙Hom 15 (projection ∘∙ h)) z
    triangle h = S.elim (λ _ → S.isSetPathImplicit) λ u →
      cong S.∣_∣₂ (sym (∘∙-assoc projection h u))

    image : Hypothesis → (y : π' 16 M.Q.fib) → Period 128 A (fst p y)
    image hyp y = T.rec (G.is-set _ _) (λ { (g , sur) →
      T.rec (G.is-set _ _) (λ { (h , covers) →
        T.rec (G.is-set _ _) (λ { (z , e) →
          multiply A (fst p y) 8 16
          ∙ cong (pos 8 ℤ[ A ]·_) (sym (homPresℤ· p y (pos 16))
            ∙ cong (fst p) (sym e) ∙ triangle h z)
          ∙ CrossBound.eight (projection ∘∙ h) z }) (covers y) })
        (Pair.cover 16 RimColumns.mono g sur hyp) }) RimColumns.generator

    project : (x : fst D) → fst bottom (fst E₃ x) ≡ x
    project x = cong (fst bottom) (sym (cong (G._· fst E₃ x) (pres1 (snd post)) ∙ G.·IdL _))
      ∙ cong snd (retEq (fst (quaternionic 14)) (1π' 16 , x))

    kernel : Hypothesis → (x : fst D) → isInKer enter x → Period 128 D x
    kernel hyp x t = T.rec (S.squash₂ _ _) (λ { (y , e) →
      subst (Period 128 D) (cong (fst bottom) e ∙ project x)
        (send {n = 128} bottom (fst p y) (image hyp y)) })
      (M.Q.Ker-A→B⊂Im-fib→A 15 (fst E₃ x)
        (to-apex x t))

abstract
  condition : Exponent 16 (π'Gr 15 R.Q) → Condition
  condition hyp x t = T.∣ 7 , kernel hyp x t ∣₁
