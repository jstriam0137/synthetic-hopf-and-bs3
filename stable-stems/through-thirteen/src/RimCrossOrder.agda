{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimCrossOrder where

-- The mixed attaching sphere generates a copy of the integers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Int using (pos; injPos)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import RimCrossAxes using (injective)
import CrossAttachment as C
import RimDirection as D
import SphereWeight
open IsGroupHom
private
  module R = D.Relative
  module Sphere (m : ℕ) where
    module S = SphereWeight.At m
    abstract
      cancel : {A B : Group₀} (e : GroupEquiv S.G A) (f : GroupHom A B) →
        isInjective f → isInjective (compGroupHom (GroupEquiv→GroupHom e) f)
      cancel e f mono x p = sym (retEq (fst e) x)
        ∙ cong (invEq (fst e)) (mono (fst (fst e) x) p ∙ sym (pres1 (snd e)))
        ∙ retEq (fst e) _

      marked : {B : Group₀} (f : GroupHom S.G B) → isInjective f →
        (n : ℕ) → pos (suc n) ℤ[ B ]· fst f S.gen ≡ Cubical.Algebra.Group.Base.GroupStr.1g (snd B) → ⊥
      marked f mono n p = snotz (injPos (sym (S.coordinate S.coord (πₙ'Sⁿ≅ℤ-idfun∙ m)
        (1π' (suc m)) (pos (suc n)) (sym (mono (pos (suc n) ℤ[ S.G ]· S.gen)
          (homPresℤ· f S.gen (pos (suc n)) ∙ p)))) ∙ pres1 (snd S.coord)))

  open Sphere 15

abstract
  infinite : (n : ℕ) → pos (suc n) ℤ[ C.V ]· R.z ≡ 1π' 16 → ⊥
  infinite = marked R.cross (cancel R.e C.a injective)
