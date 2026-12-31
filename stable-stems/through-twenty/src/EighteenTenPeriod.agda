{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTenPeriod where

-- Twice a binary element comes from the binary subgroup on S⁹.
-- That image has exponent four.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C)
open import DyadicScale using (doubles)
open import PeriodCharts using (period; along; both)
open import OddSphereFiniteness using (module Odd)
open import EighteenBinaryBounds using (A; c)
open import EighteenNineBound using (E₉)
open import EighteenNineImage using (module D; chart)
open import EighteenOctonionicCharts using (module Nine)
open import EighteenElevenFourth using (from-nine)
import BinaryReach

B = A 10
Binary = Torsion.group B (c 10) 8
p = Torsion.scale B (c 10) 2

abstract
  double : (k : ℕ) (x : fst B) → Period (2 ^ k) B x → isInIm D.include (fst p x)
  double k x t = T.map (λ { (v , q , j , w) →
    (fst E₉ v , T.∣ (v , Nine.exponent (v , T.∣ j , doubles (A 9) j v ∙ w ∣₁)) , refl ∣₁) , q })
    (BinaryReach.lift (c 9) E₉ k (fst p x)
      (sym (homPresℤ· p x (pos (2 ^ k))) ∙ cong (fst p) t ∙ IsGroupHom.pres1 (snd p))
      (from-nine x) (Odd.bounded 3 17))

  four : (z : fst D.image) → Period 4 D.image z
  four = along 4 chart (both {C 4} {C 2} 4 (period 3 1) (period 1 2))

  reduce : (k : ℕ) (x : fst B) → Period (2 ^ k) B x → Period 8 B x
  reduce k x t = T.rec (ST.squash₂ _ _) (λ { (u , q) → multiply B x 4 2
    ∙ cong (pos 4 ℤ[ B ]·_) (sym q) ∙ send {n = 4} D.include u (four u) }) (double k x t)
