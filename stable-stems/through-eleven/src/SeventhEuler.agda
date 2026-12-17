{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhEuler where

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
import StemSeven.CircleUnit as Fifth
import SeventhCup as Seventh

private
  B = typ BT
  module Shift {A D : Group₀} (e : GroupEquiv A D) (d : GroupEquiv A ℤGroup) where
    next : GroupEquiv D ℤGroup
    next = compGroupEquiv (invGroupEquiv e) d
    abstract
      at : (x : fst A) (y : fst D) → fst (fst d) x ≡ pos 1 →
        y ≡ fst (fst e) x → fst (fst next) y ≡ pos 1
      at x y r p = cong (fst (fst d)) (cong (invEq (fst e)) p ∙ retEq (fst e) x) ∙ r

  module Twelve = Shift (up 9) Fifth.top
  module Fourteen = Shift (up 11) Twelve.next

  b12 : coHom 12 B
  b12 = fst (by 10 c) (power c)
  abstract
    swap10 : (x : coHom 10 B) → fst (by 10 c) x ≡ fst (fst (up 9)) x
    swap10 x = reveal 10 c x ∙ gradedComm-⌣ 2 10 c x
      ∙ cong (λ p → subst (λ k → coHom k B) p (x ⌣ c))
        (isSetℕ _ _ (+'-comm 10 2) refl) ∙ transportRefl _ ∙ sym (step 9 x)
    swap12 : (x : coHom 12 B) → fst (by 12 c) x ≡ fst (fst (up 11)) x
    swap12 x = reveal 12 c x ∙ gradedComm-⌣ 2 12 c x
      ∙ cong (λ p → subst (λ k → coHom k B) p (x ⌣ c))
        (isSetℕ _ _ (+'-comm 12 2) refl) ∙ transportRefl _ ∙ sym (step 11 x)

    u12 : fst (fst Twelve.next) b12 ≡ pos 1
    u12 = Twelve.at (power c) b12 Fifth.top-unit (swap10 (power c))

top : GroupEquiv (coHomGr 14 B) ℤGroup
top = Fourteen.next

abstract
  top-unit : fst (fst top) (Seventh.power c) ≡ pos 1
  top-unit = Fourteen.at b12 (Seventh.power c) u12 (swap12 b12)
