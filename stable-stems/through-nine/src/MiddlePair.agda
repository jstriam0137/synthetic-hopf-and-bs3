{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MiddlePair where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; suspFun; north)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.PairCollapse using (inc; pair; module Under)
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; module BM; Null; contract; move-exp)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.NineRunLift as Lift7
open import Cubical.Foundations.Equiv using (idEquiv)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)

-- The middle two cells become a 7-cell and an 8-cell after two
-- suspensions. In dimension twelve both spherical terms vanish.
private
  module Cone (u : S₊ 7 → S₊ 7) where
    i = inc u
    module M = BM 7 7 12 i (sphereConnected 7)
      (inrConnected 8 (λ _ → tt) u (isConnected→isConnectedFun 8 (sphereConnected 7))) (1 , refl)

    abstract
      vanish : Null 11 (P.cofib u)
      vanish y b = T.rec T.squash₁ (λ { (v , t) →
        T.rec T.squash₁ (λ p → Tr.rec T.squash₁
          (λ q → T.∣ sym t ∙ cong (i ∘_) p ∙ funExt (λ _ → q) ∣₁)
          (fst (isConnectedPath 1 conn (i north) b)))
          (contract 11 {A = S₊∙ 7} (isConnectedSubtr 2 6 (sphereConnected 7))
            (λ _ → isContr→isProp (fifth-stem 0) _ _) v north) })
        (M.factor (Under.sphere u) y
          (contract 11 {A = S₊∙ 8} (isConnectedSubtr 2 7 (sphereConnected 8))
            (λ _ → isContr→isProp (fourth-stem 2) _ _) _ _))
        where
        conn : isConnected 2 (P.cofib u)
        conn = isConnectedCofib 0 (isConnectedFunCancel' u (λ _ → tt) 1
          (isConnected→isConnectedFun 2 (isConnectedSubtr 2 6 (sphereConnected 7)))
          (isConnected→isConnectedFun 1 (isConnectedSubtr 1 7 (sphereConnected 7))))

  abstract
    middle : (u : S₊ 5 → S₊ 5) → Null 11 (Susp (Susp (P.cofib u)))
    middle u = subst (Null 11) (ua (quotient 2 u (idEquiv _)))
      (Cone.vanish (up 2 u))

module On (e : Enhanced) where
  open Enhanced e
  open Lift7.On e using (X₄; X₆)
  j : X₄ → X₆
  j = inc a₅ ∘ inc a₄

  abstract
    vanish : Null 11 (P.cofib (up 2 j))
    vanish = subst (Null 11) (sym (ua (quotient 2 j (pair a₄ a₅)))) (middle _)
