{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DifferenceOfHalves where

-- A choice of sign for the halves of one nonzero involution detects
-- equality across every fibre of multiplication by two.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import DyadicPowers using (dyadic)
open import DyadicScale using (doubles)
open IsGroupHom

module At (G : Group₀) (c : Comm G) (w h : fst G)
  (period : dyadic G 1 w ≡ GroupStr.1g (snd G)) (mark : dyadic G 1 h ≡ w)
  (orient : (z : fst G) → dyadic G 1 z ≡ w → (z ≡ h) ⊎ (GroupStr.inv (snd G) z ≡ h)) where
  private
    module A = GroupStr (snd G)
    module V = GroupTheory G
    two = Torsion.scale G c 2
    abstract
      reverse : A.inv h ≡ h A.· w
      reverse = sym (V.invUniqueR {g = h} {h = h A.· w}
        (A.·Assoc h h w ∙ cong (A._· w) mark ∙ period))

      shift : (x y : fst G) → dyadic G 1 x ≡ dyadic G 1 y →
        dyadic G 1 (h A.· (x A.· A.inv y)) ≡ w
      shift x y e = doubles G 1 _ ∙ pres· (snd two) h (x A.· A.inv y)
        ∙ cong (fst two h A.·_) (pres· (snd two) x (A.inv y)
          ∙ cong₂ A._·_ (sym (doubles G 1 x) ∙ e ∙ doubles G 1 y) (presinv (snd two) y)
          ∙ A.·InvR _) ∙ A.·IdR _ ∙ sym (doubles G 1 h) ∙ mark

  abstract
    cases : (x y : fst G) → dyadic G 1 x ≡ dyadic G 1 y →
      (x A.· A.inv y ≡ A.1g) ⊎ (x A.· A.inv y ≡ w)
    cases x y e with orient (h A.· (x A.· A.inv y)) (shift x y e)
    ... | inl p = inl (V.·CancelL h (p ∙ sym (A.·IdR h)))
    ... | inr p = inr (V.·CancelL h (sym (V.invInv _) ∙ cong A.inv p ∙ reverse))

    separate : (x y z : fst G) → dyadic G 1 x ≡ dyadic G 1 y →
      z ≡ x A.· A.inv y → ¬ (z ≡ w) → z ≡ A.1g
    separate x y z e a n with cases x y e
    ... | inl p = a ∙ p
    ... | inr p = Empty.rec (n (a ∙ p))

    equal : (x y z : fst G) → z ≡ x A.· A.inv y → z ≡ A.1g → x ≡ y
    equal x y z a e = V.·CancelR (A.inv y) (sym a ∙ e ∙ sym (A.·InvR y))
