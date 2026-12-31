{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TernaryRelativeImage where

-- A connecting homomorphism has, away from a scalar invertible
-- at 3, a single cyclic direction. Any primitive value of that
-- direction tests the full image in an exponent-three target.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse)
open import ThreeByThree using (Period)
open import PrimaryHeight using (cancel)
import ThirdPrimitive
import InducedTransfer
open IsGroupHom

module At {B C D Z : Group₀} (d : GroupHom B C) (i : GroupHom D C)
  (c : Comm D) (g : fst D) (span : (x : fst D) → Σ[ n ∈ ℕ ] pos n ℤ[ D ]· g ≡ x)
  (k m : ℕ) (u : Inverse 3 k) (v : Inverse 3 m)
  (cover : (x : fst C) → isInIm i (pos k ℤ[ C ]· x))
  (lifted : (x : fst D) → isInIm d (fst i (pos m ℤ[ D ]· x)))
  (r : GroupHom B Z) (periodic : (x : fst B) → Period 3 Z (fst r x))
  (kills : (x : fst B) → isInKer d x → isInKer r x) where
  private
    module A = GroupStr (snd Z)
    j = compGroupHom (Torsion.scale D c m) i
    module L = InducedTransfer.Along d j r kills lifted

    abstract
      period : (x : fst D) → Period 3 Z (fst L.map x)
      period x = T.rec (A.is-set _ _) (λ { (y , t) → subst (Period 3 Z) (sym (L.value x y t))
        (periodic y) }) (lifted x)

      project : (x : fst D) (y : fst B) → fst d y ≡ fst i x →
        fst L.map x ≡ pos m ℤ[ Z ]· fst r y
      project x y t = L.value x (pos m ℤ[ B ]· y)
        (homPresℤ· d y (pos m) ∙ cong (pos m ℤ[ C ]·_) t ∙ sym (homPresℤ· i x (pos m)))
        ∙ homPresℤ· r y (pos m)

    module Action = ThirdPrimitive.Action c L.map g (period g)

  module From (w : fst D) (prim : (z : fst D) → ¬ (w ≡ pos 3 ℤ[ D ]· z))
    (b : fst B) (e : fst d b ≡ fst i w) (t : isInKer r b) where
    private
      abstract
        first : isInKer L.map g
        first = Action.detect w prim (project w b e ∙ cong (pos m ℤ[ Z ]·_) t ∙ rUnitℤ· Z (pos m))
          (pos (fst (span w))) (sym (snd (span w)))

        axis : (x : fst D) → isInKer L.map x
        axis x = let n , h = span x in cong (fst L.map) (sym h) ∙ homPresℤ· L.map g (pos n)
          ∙ cong (pos n ℤ[ Z ]·_) first ∙ rUnitℤ· Z (pos n)

    abstract
      vanish : (x : fst B) → isInKer r x
      vanish x = cancel {Z} 3 k u _ (periodic x) (sym (homPresℤ· r x (pos k)) ∙
        cancel {Z} 3 m v _ (periodic y) (T.rec (A.is-set _ _) (λ { (a , p) →
          sym (project a y (homPresℤ· d x (pos k) ∙ sym p)) ∙ axis a }) (cover (fst d x))))
        where
        y : fst B
        y = pos k ℤ[ B ]· x
