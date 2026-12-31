{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BoundedThreshold where

-- Bounds on p-divisibility descend along multiplication squares and
-- combine across exact sequences. Neither the fibre nor the middle
-- group needs an a priori integral exponent.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MultipleLift using (Divides)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import PrimaryHeight using (Threshold; powers; cancel)
import TorsionLifts
open IsGroupHom

abstract
  transfer : {A B : Group₀} (j : GroupHom A B) (p k m : ℕ) → Inverse p m →
    Killed (m · k) A → Divides (p · k) j → Threshold p k B
  transfer {A} {B} j p k m u small d x t y e = cancel {B} p m u x t
    (cong (pos m ℤ[ B ]·_) (sym e) ∙ sym (multiply B y m k)
    ∙ T.rec (GroupStr.is-set (snd B) _ _) (λ { (v , r , a) →
      cong (pos (m · k) ℤ[ B ]·_) (sym a) ∙ send {n = m · k} j v (small v) })
      (TorsionLifts.lift j (p · k) d y (multiply B y p k ∙ cong (pos p ℤ[ B ]·_) e ∙ t)))

module Exact {A B D : Group₀} (i : GroupHom A B) (d : GroupHom B D)
  (exact : (x : fst B) → isInKer d x → isInIm i x) where
  private module B = GroupStr (snd B)
  abstract
    bound : (p m k l : ℕ) → Inverse p m → Killed (m · k) A →
      Threshold (p · k) l D → Threshold p (k · l) B
    bound p m k l u small h x t z e = cancel {B} p m u x t (T.rec (B.is-set _ _)
      (λ { (y , r) → cong (pos m ℤ[ B ]·_) (sym e ∙ multiply B z k l
        ∙ cong (pos k ℤ[ B ]·_) (sym r)) ∙ sym (multiply B (fst i y) m k)
        ∙ send {n = m · k} i y (small y) })
      (exact _ (h _ (send {n = p · k} d _ (multiply B _ p k ∙ cong (pos p ℤ[ B ]·_)
         (sym (multiply B z k l) ∙ e) ∙ t)) (fst d z) (sym (homPresℤ· d z (pos l))))))

    ternary : (m : ℕ) → Inverse 3 m → Killed (m · 3) A →
      Threshold 3 9 D → Threshold 3 27 B
    ternary m u small h = bound 3 m 3 9 u small longer
      where
      longer : Threshold 9 9 D
      longer x t z e = h x (h _ (sym (multiply D x 3 3) ∙ t)
        (pos 3 ℤ[ D ]· z) (powers D z 9 3 ∙ cong (pos 3 ℤ[ D ]·_) e)) z e
