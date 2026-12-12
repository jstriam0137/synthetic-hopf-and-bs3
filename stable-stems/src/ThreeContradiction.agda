{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeContradiction where

-- A comparison of the required bottom degree cannot exist over CP⁴.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Nat using (ℕ; _·_; snotz)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Sn using (S₊)
open import PowerExtension using (o; b)
open import CrossPower using (induced)
open import JoinPower using (weight)
open import ThreeComparison using (Family; X; Z; compare)
open import PowerBottom using (obstruction)

abstract
  impossible : (n : ℕ) → ¬ (((2 · n) · 8) mod 3 ≡ 0) →
    (g : Family) (f : X o → Z o) → g (b 4) ≡ induced n f →
    (p : S₊ 7 → X o) (q : Z o ≃ S₊ 7) → weight 7 (fst q ∘ f ∘ p) ≡ 2 → ⊥
  impossible n a g f e p q h = obstruction ((2 · n) · 8) a (compare n g f e p q h)

  residue : ¬ (((2 · 1280) · 8) mod 3 ≡ 0)
  residue = snotz
