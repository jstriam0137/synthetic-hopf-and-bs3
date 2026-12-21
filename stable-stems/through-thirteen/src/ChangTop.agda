{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangTop where

-- The projection on the highest cell induces an isomorphism in
-- degree 17. Thus a change of filling of 4α is fully visible on top.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem)
open import ChangPair using (module At)
import ChangDetection as D
import ChangLift as L

open At 15

private
  e = fst (Stem.step 3 8)
  input : (x : fst C) → L.Five.Output (invEq e x) (1π' 16)
  input x = L.B.choose (invEq e x) (1π' 16) (isContr→isProp (fourth-stem 6) _ _)

section : fst C → fst A
section x = fst (input x)

abstract
  projects : (x : fst C) → fst top (section x) ≡ x
  projects x = snd (snd (input x)) ∙ secEq e x

  injective : isInjective top
  injective x = D.Five.kernel x (isContr→isProp (fourth-stem 7) _ _)

chart : GroupEquiv A C
chart = BijectionIsoToGroupEquiv (bijIso top injective (λ x → T.∣ section x , projects x ∣₁))
