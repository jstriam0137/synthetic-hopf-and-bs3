{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyStableImage where

-- The suspension maps from S¹⁵ to S¹⁷ are equivalences.
-- Stabilization on S¹⁷ is injective by the joint Hopf test on S¹⁸.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
import JamesSuspension
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import MarkedSixth using (sixth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (Comm)
open import StablePrecomposition using (module StableRight)
open import WhiteheadHalfFifteen using (representative; half; twice)
open import BinaryDescent using (module Step; from-primary)
open import BinaryBounds using (Upper)
open import TwentyUpperParity using (from-eighteen; before)
open import TwentyRimDouble using (E₁₇; module J)
import TwentyRimColumn
import TwentyBinary
open IsGroupHom

A : ℕ → Group₀
A n = π'Gr (19 + n) (S₊∙ n)
c : (n : ℕ) → Comm (A n)
c n = π'-comm (18 + n) {A = S₊∙ n}
module Fifteen = JamesSuspension.Next 13 32 using (module Current; module InRange; E)
module Sixteen = JamesSuspension.Next 14 33 using (module Current; module InRange; E)
module Seventeen = JamesSuspension.Next 15 34 using (module Current)
E₁₅ = Fifteen.E
E₁₆ = Sixteen.E
stable₁₇ = compGroupHom E₁₇ from-eighteen
stable₁₆ = compGroupHom E₁₆ stable₁₇
stable₁₅ = compGroupHom E₁₅ stable₁₆

private
  abstract
    zero : (x : π' 35 (S₊∙ 29)) → isInKer Fifteen.Current.attaching x
    zero = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      let pre = StableRight.precompose 6 21 u (S₊∙ 15)
          post = π'∘∙Hom 34 representative
          v = ST.∣ u ∣₂
      in cong (fst pre) (sym twice) ∙ homPresℤ· pre half (pos 2)
        ∙ sym (homPresℤ· post v (pos 2))
        ∙ cong (fst post) (Chart.period 1 _ (sixth-stem 21) v) ∙ pres1 (snd post)

abstract
  fifteen-mono : isInjective E₁₅
  fifteen-mono x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t ∙ zero v })
    (Fifteen.Current.preimage (8 , refl) (7 , refl) x p)
  fifteen-onto : isSurjective E₁₅
  fifteen-onto = Fifteen.InRange.onto (9 , refl) (8 , refl)
    λ x _ → isContr→isProp (fifth-stem 22) x _

  sixteen-onto : isSurjective E₁₆
  sixteen-onto = Sixteen.InRange.onto (11 , refl) (10 , refl)
    λ x _ → isContr→isProp (fourth-stem 25) x _

  sixteen-mono : isInjective E₁₆
  sixteen-mono x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
    ∙ cong (fst Sixteen.Current.attaching) (isContr→isProp (fifth-stem 24) v _)
    ∙ pres1 (snd Sixteen.Current.attaching) })
    (Sixteen.Current.preimage (10 , refl) (9 , refl) x p)

  seventeen-mono : isInjective E₁₇
  seventeen-mono x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → sym t
    ∙ cong (fst Seventeen.Current.attaching) (isContr→isProp (fourth-stem 27) v _)
    ∙ pres1 (snd Seventeen.Current.attaching) })
    (Seventeen.Current.preimage (12 , refl) (11 , refl) x p)

  mono : isInjective stable₁₇
  mono x p = seventeen-mono x (TwentyRimColumn.joint _ (before _ p) (J.suspends x))

first : GroupEquiv (A 15) (A 16)
first = BijectionIsoToGroupEquiv (bijIso E₁₅ fifteen-mono fifteen-onto)

second : GroupEquiv (A 16) (A 17)
second = BijectionIsoToGroupEquiv (bijIso E₁₆ sixteen-mono sixteen-onto)

abstract
  seventeen : Upper {A 17} 8 (c 17)
  seventeen = Step.via-mono (c 17) (c 22) stable₁₇ mono 8
    (from-primary (A 22) (c 22) 8 (TwentyBinary.upper 0))

  sixteen : Upper {A 16} 8 (c 16)
  sixteen = Step.via-mono (c 16) (c 17) E₁₆ sixteen-mono 8 seventeen

  fifteen : Upper {A 15} 8 (c 15)
  fifteen = Step.via-mono (c 15) (c 16) E₁₅ fifteen-mono 8 sixteen
