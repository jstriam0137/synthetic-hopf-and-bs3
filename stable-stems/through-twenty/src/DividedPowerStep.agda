{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DividedPowerStep where

-- A multiplicative recurrence for divided powers in a torsion-free
-- cohomology group. The coefficient is passed by a small integer
-- equality, with no normalization of repeated cup products.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Int using (ℤ; pos; abs; ·lCancel)
open import Cubical.Data.Nat using (ℕ; suc; _·_; isSetℕ; snotz; module PlusBis)
open import Cubical.Algebra.Group.Morphisms using (GroupIso; GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; ℤ·≡·)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (assoc-⌣)
open import StemSeven.JamesPowers using (mul; right; left)
open import StemThree.TwoPrimaryReadout using (multiply)
open PlusBis

abstract
  cancel : {X : Type₀} (d : ℕ) (coord : GroupIso (coHomGr d X) ℤGroup)
    (k : ℕ) (u v : coHom d X) → mul (suc k) u ≡ mul (suc k) v → u ≡ v
  cancel {X} d coord k u v p = isoFunInjective (fst coord) u v
    (·lCancel n (fst read u) (fst read v)
      (ℤ·≡· n (fst read u) ∙ sym (homPresℤ· read u n)
      ∙ cong (fst read) p ∙ homPresℤ· read v n
      ∙ sym (ℤ·≡· n (fst read v))) (λ q → snotz (cong abs q)))
    where
    n : ℤ
    n = pos (suc k)
    read : GroupHom (coHomGr d X) ℤGroup
    read = GroupIso→GroupHom coord

module At {X : Type₀} (u : coHom 2 X) (m n : ℕ) where
  private
    a = suc m
    b = suc n
    d = 2 +' (a +' b)

    abstract
      assoc : (x : coHom a X) (y : coHom b X) → u ⌣ (x ⌣ y) ≡ (u ⌣ x) ⌣ y
      assoc x y = assoc-⌣ 2 a b u x y
        ∙ cong (λ p → subst (λ k → coHom k X) p ((u ⌣ x) ⌣ y))
          (isSetℕ _ _ (sym (+'-assoc 2 a b)) refl) ∙ transportRefl _

  abstract
    step : (c : GroupIso (coHomGr d X) ℤGroup)
      (x : coHom a X) (y : coHom b X) (z : coHom (a +' b) X)
      (x' : coHom (2 +' a) X) (z' : coHom d X)
      (i j k l : ℕ) → j · k ≡ suc i · l →
      u ⌣ x ≡ mul (suc i) x' → x ⌣ y ≡ mul j z → u ⌣ z ≡ mul k z' →
      x' ⌣ y ≡ mul l z'
    step c x y z x' z' i j k l e f g h = cancel d c i _ _
      (sym (left (2 +' a) b (suc i) x' y) ∙ cong (_⌣ y) (sym f) ∙ sym (assoc x y)
        ∙ cong (u ⌣_) g ∙ right 2 (a +' b) j u z ∙ cong (mul j) h
        ∙ sym (multiply (coHomGr d X) z' j k) ∙ cong (λ v → mul v z') e
        ∙ multiply (coHomGr d X) z' (suc i) l)
