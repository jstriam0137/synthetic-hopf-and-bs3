{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CircleUnit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ; module PlusBis)
open import Cubical.Data.Int using (pos)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open import TorusSmallRestriction using (BT)
open import StemSeven.FifthClass using (by; reveal; power)
open import StemSeven.CircleFifth using (c; coordinate; unit; step; up)
open PlusBis

private
  B = typ BT
  module Shift {A D : Group₀} (e : GroupEquiv A D) (d : GroupEquiv A ℤGroup) where
    next : GroupEquiv D ℤGroup
    next = compGroupEquiv (invGroupEquiv e) d
    abstract
      at : (x : fst A) (y : fst D) → fst (fst d) x ≡ pos 1 →
        y ≡ fst (fst e) x → fst (fst next) y ≡ pos 1
      at x y r p = cong (fst (fst d)) (cong (invEq (fst e)) p ∙ retEq (fst e) x) ∙ r

  module Four = Shift (up 1) coordinate
  module Six = Shift (up 3) Four.next
  module Eight = Shift (up 5) Six.next
  module Ten = Shift (up 7) Eight.next

  b4 : coHom 4 B
  b4 = fst (by 2 c) c
  b6 : coHom 6 B
  b6 = fst (by 4 c) b4
  b8 : coHom 8 B
  b8 = fst (by 6 c) b6
  abstract
    swap2 : (x : coHom 2 B) → fst (by 2 c) x ≡ fst (fst (up 1)) x
    swap2 x = reveal 2 c x ∙ gradedComm-⌣ 2 2 c x
      ∙ cong (λ p → subst (λ k → coHom k B) p (x ⌣ c))
        (isSetℕ _ _ (+'-comm 2 2) refl) ∙ transportRefl _ ∙ sym (step 1 x)
    swap4 : (x : coHom 4 B) → fst (by 4 c) x ≡ fst (fst (up 3)) x
    swap4 x = reveal 4 c x ∙ gradedComm-⌣ 2 4 c x
      ∙ cong (λ p → subst (λ k → coHom k B) p (x ⌣ c))
        (isSetℕ _ _ (+'-comm 4 2) refl) ∙ transportRefl _ ∙ sym (step 3 x)
    swap6 : (x : coHom 6 B) → fst (by 6 c) x ≡ fst (fst (up 5)) x
    swap6 x = reveal 6 c x ∙ gradedComm-⌣ 2 6 c x
      ∙ cong (λ p → subst (λ k → coHom k B) p (x ⌣ c))
        (isSetℕ _ _ (+'-comm 6 2) refl) ∙ transportRefl _ ∙ sym (step 5 x)
    swap8 : (x : coHom 8 B) → fst (by 8 c) x ≡ fst (fst (up 7)) x
    swap8 x = reveal 8 c x ∙ gradedComm-⌣ 2 8 c x
      ∙ cong (λ p → subst (λ k → coHom k B) p (x ⌣ c))
        (isSetℕ _ _ (+'-comm 8 2) refl) ∙ transportRefl _ ∙ sym (step 7 x)

    u4 : fst (fst Four.next) b4 ≡ pos 1
    u4 = Four.at c b4 unit (swap2 c)
    u6 : fst (fst Six.next) b6 ≡ pos 1
    u6 = Six.at b4 b6 u4 (swap4 b4)
    u8 : fst (fst Eight.next) b8 ≡ pos 1
    u8 = Eight.at b6 b8 u6 (swap6 b6)

top : GroupEquiv (coHomGr 10 B) ℤGroup
top = Ten.next

abstract
  top-unit : fst (fst top) (power c) ≡ pos 1
  top-unit = Ten.at b8 (power c) u8 (swap8 b8)
