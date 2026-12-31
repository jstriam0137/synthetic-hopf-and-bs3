{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenFiveSignal where

-- The long-class detector only uses the failure of every odd
-- multiple to have period four. This survives Toda reversal,
-- including an unknown degree map in the duality comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import SuspensionComposition using (S)
open import NineteenHighFive using (X)
open import LongSignal using (Tall; pull; module At)
import StemSeven.EtaPre as Pre

module Check (Target : Type₀) (small : isProp Target) where
  private module A = At X (π'-comm 63 {A = S 45})
  Goal : fst X → Type₀
  Goal x = Tall X x → Target
  prop : (x : fst X) → isProp (Goal x)
  prop x = isPropΠ λ _ → small

  abstract
    inverse : (x : fst X) → Goal x → Goal (GroupStr.inv (snd X) x)
    inverse x p t = p (pull A.minus x t)

    pre : (h : S 63 →∙ S 63) (x : fst X) → Goal x →
      Goal (ST.map (_∘∙ suspFun∙ (fst h)) x)
    pre h x p t = p (pull (Pre.With.At.by h (S 45)) x
      (subst (λ j → Tall X (ST.map (_∘∙ j) x)) (Pre.With.to-normal h) t))
