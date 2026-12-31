{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenLowerPassage where

-- Prove that suspension from S¹² to S¹³ in the sixteenth diagonal is an isomorphism.

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
import JamesSuspension
open IsGroupHom

A₁₁ = π'Gr 26 (S₊∙ 11)
A₁₂ = π'Gr 27 (S₊∙ 12)
A₁₃ = π'Gr 28 (S₊∙ 13)
module Eleven = JamesSuspension.Next 9 24
module Twelve = JamesSuspension.Next 10 25
module Thirteen = JamesSuspension.Next 11 26
E₁₁ = Eleven.E
E₁₂ = Twelve.E
E₁₃ = Thirteen.E

abstract
  eleven : isSurjective E₁₁
  eleven = Eleven.InRange.onto (5 , refl) (4 , refl)
    λ x _ → isContr→isProp (fifth-stem 14) x _

  twelve : isSurjective E₁₂
  twelve = Twelve.InRange.onto (7 , refl) (6 , refl)
    λ x _ → isContr→isProp (fourth-stem 17) x _

  mono : isInjective E₁₂
  mono x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
    ∙ cong (fst Twelve.Current.attaching) (isContr→isProp (fifth-stem 16) v _)
    ∙ pres1 (snd Twelve.Current.attaching) })
    (Twelve.Current.preimage (6 , refl) (5 , refl) x p)

  injective : isInjective E₁₃
  injective x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
    ∙ cong (fst Thirteen.Current.attaching) (isContr→isProp (fourth-stem 19) v _)
    ∙ pres1 (snd Thirteen.Current.attaching) })
    (Thirteen.Current.preimage (8 , refl) (7 , refl) x p)

step : GroupEquiv A₁₂ A₁₃
step = BijectionIsoToGroupEquiv (bijIso E₁₂ mono twelve)
