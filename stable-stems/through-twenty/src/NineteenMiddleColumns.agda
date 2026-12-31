{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module NineteenMiddleColumns where

-- The two-primary eighth-order column W₁₆(3ν) is already monic.
-- The Hopf comparison bounds the integral kernel by two-torsion,
-- so W₁₆ν has exact order 24. This fills the next James column.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Range using (module Stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StemSeven.TorsionTransfer using (two)
open import SuspensionComposition using (iterate)
open import EighteenRimDouble using (H₁₆; module C; module J; twice)
open import EighteenRimPeriod using (P)
open import EighteenBinaryBounds using (module Third)
open import EighteenOrders using (sixteen-mono; seventeen-mono)
import EighteenMiddleColumns as Earlier
import CyclicHopfPeriod
import JamesInvariant
import JamesGap
import JamesSuspension
open IsGroupHom

module Thirteen = JamesInvariant.James 11 29 (5 , refl) (4 , refl)
module Fourteen = JamesGap.At 12 30
module Fifteen = JamesGap.At 13 31 using (E; injective; onto)
module Sixteen = JamesGap.At 14 32
module Seventeen = JamesSuspension.Next 15 33
A₁₃ = π'Gr 31 (S₊∙ 13)
A₁₄ = π'Gr 32 (S₊∙ 14)
A₁₅ = π'Gr 33 (S₊∙ 15)
A₁₆ = π'Gr 34 (S₊∙ 16)
A₁₇ = π'Gr 35 (S₊∙ 17)
A₁₈ = π'Gr 36 (S₊∙ 18)
E₁₃ = Thirteen.E
E₁₄ = Fourteen.E
E₁₅ = Fifteen.E
E₁₆ = Sixteen.E
E₁₇ = Seventeen.E
H₁₄ = Thirteen.H

private
  module R = CyclicHopfPeriod.At 23 (third-stem 26) (third-stem 24)
    (π'-comm 32 {A = S₊∙ 31}) (π'-comm 30 {A = S₊∙ 29})
    idGroupHom P (compGroupHom P H₁₆) (λ x _ → T.∣ x , refl ∣₁) using (module Given)
  module K = R.Given (T.map (λ { (k , p) → k ,
    cong (k ℤ[ J.Z ]·_) (cong (fst H₁₆) (cong (fst P) (third-stem-at-one 26))) ∙ p }) twice)
    using (joint)

abstract
  column : isInjective P
  column x p =
    let r = K.joint x p (cong (fst H₁₆) p ∙ pres1 (snd H₁₆))
        i , t = Third.cover x (Third.At.reduce (two 1) 1 x r)
    in sym t ∙ cong (fst Third.line) (sixteen-mono i (cong (fst P) t ∙ p)) ∙ pres1 (snd Third.line)

  seventeen : isSurjective E₁₇
  seventeen = Seventeen.InRange.onto (14 , refl) (13 , refl) seventeen-mono

  sixteen : isSurjective E₁₆
  sixteen = Sixteen.InRange.onto (12 , refl) (11 , refl) column

  fifteen : isSurjective E₁₅
  fifteen = Fifteen.onto (10 , refl) (9 , refl) (fourth-stem 23)

  fourteen : isSurjective E₁₄
  fourteen = Fourteen.onto (8 , refl) (7 , refl) (fifth-stem 20)

  hopf : isSurjective H₁₄
  hopf x = Thirteen.exact-P x (Earlier.zero x)

step₁₆ : GroupEquiv A₁₆ A₁₇
step₁₆ = BijectionIsoToGroupEquiv (bijIso E₁₆
  (Sixteen.injective (11 , refl) (10 , refl) (fourth-stem 25)) sixteen)

step₁₅ : GroupEquiv A₁₅ A₁₆
step₁₅ = BijectionIsoToGroupEquiv (bijIso E₁₅
  (Fifteen.injective (9 , refl) (8 , refl) (fifth-stem 22)) fifteen)

pair : GroupEquiv A₁₅ A₁₇
pair = compGroupEquiv step₁₅ step₁₆
