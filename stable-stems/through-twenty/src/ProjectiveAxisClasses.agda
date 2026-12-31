{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProjectiveAxisClasses where

-- The four nonzero entries in the loop family give one main class
-- and three equations. We keep the equations as ordinary homogeneous
-- operations, so that they can also be pulled back along a fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import AdamsTerms using (H)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import SuspendedProjectiveClass using (K)

module At (U : Pointed₀) (x v : fst (H U 51)) (w : fst (H U 61)) where
  private
    infixr 22 _⊕_
    _⊕_ : ∀ {d} → fst (H U d) → fst (H U d) → fst (H U d)
    _⊕_ {d} = AbGroupStr._+_ (snd (H U d))

  y : fst (H U 52)
  y = SqRed⁺ 51 1 v

  z : fst (H U 60)
  z = SqRed⁺ 54 6 (SqRed⁺ 51 3 x)

  h : fst (H U 55)
  h = SqRed⁺ 52 3 y ⊕ SqRed⁺ 51 4 x

  m : fst (H U 60)
  m = SqRed⁺ 54 6 (SqRed⁺ 52 2 y) ⊕ z ⊕ SqRed⁺ 52 8 y

  -- Turning on column six changes m by Sq⁹v and leaves Sq¹m fixed.
  augmented : fst (H U 60)
  augmented = SqRed⁺ 59 1 (SqRed⁺ 51 8 v) ⊕ m

  a : fst (H U 63)
  a = SqRed⁺ 61 2 (SqRed⁺ 60 1 m)

  seventh : fst (H U 63)
  seventh = SqRed⁺ 61 2 w ⊕ SqRed⁺ 55 8 (SqRed⁺ 51 4 x)

  eighth : fst (H U 64)
  eighth = SqRed⁺ 62 2 (SqRed⁺ 61 1 w) ⊕ SqRed⁺ 60 4 z ⊕ SqRed⁺ 56 8 (SqRed⁺ 52 4 y)

module Maps (U : Pointed₀) (x v : U →∙ K 51) (w : U →∙ K 61) =
  At U ∣ x ∣₂ ∣ v ∣₂ ∣ w ∣₂
