{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableFiveMono where

-- Every S⁹ → S⁵ factors in the homotopy set through the suspended
-- quaternionic projection. Thus its composite with S¹² → S⁹
-- factors through π₁₂(S⁸), which vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.TwoRims using (four)
open import StableStems.ClassicalLow using (first; first-at-one)
open import SecondStem using (second-stem)
open import StableStems.Vanishing using (fourth-stem)
import StemSeven.JamesBound as B
import StemSeven.OddKernel as K
import UnstableEta as Eta
import UnstableFive as Five

private
  module A = Five.Given q chart Eta.boundary four Eta.cases-eight
    (first 4) (first-at-one 4) (second-stem 3)
  module M = B.Five.M
  forget : M.Q.fib →∙ M.X
  forget = fst , refl

  abstract
    factors : (a : S₊∙ 12 →∙ S₊∙ 9) (x : π' 8 (S₊∙ 7)) →
      ST.map (_∘∙ a) (ST.map (suspMap 7) (ST.map (q ∘∙_) x)) ≡ 1π' 12
    factors a = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ST.∣_∣₂ (cong (_∘∙ a) (suspend-composite-at 6 7 q u)
        ∙ ∘∙-assoc (suspMap 6 q) (suspMap 7 u) a)
      ∙ cong (fst (π'∘∙Hom 11 (suspMap 6 q)))
          (isContr→isProp (fourth-stem 2) ST.∣ suspMap 7 u ∘∙ a ∣₂ (1π' 12))
      ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 11 (suspMap 6 q)))

    kill : (a : S₊∙ 12 →∙ S₊∙ 9) (x : π' 9 (S₊∙ 5)) → ST.map (_∘∙ a) x ≡ 1π' 12
    kill a x = let i = invEq (fst A.nine-five) x in
      cong (ST.map (_∘∙ a)) (sym (secEq (fst A.nine-five) x))
      ∙ factors a (fst (fst (first 4)) i)

    column : (x : π' 12 (S₊∙ 9)) → isInKer K.Five.column x
    column = ST.elim (λ _ → ST.isSetPathImplicit) λ a →
      cong ST.∣_∣₂ (sym (∘∙-assoc forget M.rim a)) ∙ kill a ST.∣ forget ∘∙ M.rim ∣₂

abstract
  injective : isInjective B.Five.suspension
  injective x p = T.rec (ST.squash₂ _ _) (λ { (v , e) → sym e ∙ column v })
    (K.Five.trace (1 , refl) (0 , refl) x p)
