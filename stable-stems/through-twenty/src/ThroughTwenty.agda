{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThroughTwenty where

-- The sphere tower used in the interval through stem twenty.
-- Each geometric choice gives the same counts, computed directly
-- from the checked profiles by reduction.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import BinaryTowerLES using (V; module Op)
open import ExactAccounting using (Estimate)
open import TowerEstimate as Count using (Tower; at-end; Silent; Separated; estimate)
import StableTimeline
open import StableTower
import StableDivision
import TowerPrimary as Binary
open import StemThree.FiniteFamilyBound using (ImageBound)

S = S₊∙ 46

module Chosen (t₁₂ : T₁₂) where
  open StableTimeline.Suffix t₁₂ using (tower₀)

  stages : Tower S
  stages = fst tower₀

  abstract
    finish : (j : ℕ) → j ≤ 19 → Op.Halves (V (14 + (j + 32)) (Count.last stages))
    finish j h = at-end tower₀ (14 + (j + 32)) (StableDivision.positive t₁₂ j h)

    reduced : (j : ℕ) → j ≤ 18 → Binary.Reduced (V (14 + (j + 32)) S)
    reduced j h = Binary.reduced-at tower₀ (13 + (j + 32)) (StableDivision.odd t₁₂ j h)

    count : (j : ℕ) → j ≤ 19 → {D : Group₀} (f : GroupHom (V (14 + (j + 32)) S) D) →
      Separated f → ImageBound (Count.upper stages (12 + (j + 32))) (fst f)
    count j h = Binary.count stages (12 + (j + 32)) (finish j h)

    empty13 : Silent stages 58
    empty13 = tt , tt , tt , tt , tt , tt , tt , tt , tt , tt , tt , tt , tt

    upper15 : Count.upper stages 58 ≡ 512
    upper15 = refl

    lower14 : Count.lower stages 58 ≡ 32
    lower14 = refl

    odd13 : Op.Halves (V 58 S)
    odd13 = Count.descend stages 58 empty13 (at-end tower₀ 58 (StableDivision.positive t₁₂ 12 (7 , refl)))

    count15 : {D : Group₀} (f : GroupHom (V 60 S) D) → Separated f → Op.Odd (V 58 S) →
      Estimate f (V 59 S) 512 32
    count15 f d h = estimate stages 58 empty13
      (at-end tower₀ 58 (StableDivision.positive t₁₂ 12 (7 , refl))) h
      (at-end tower₀ 60 (StableDivision.positive t₁₂ 14 (5 , refl))) f d

abstract
  count15 : {D : Group₀} (f : GroupHom (V 60 S) D) → Separated f → Op.Odd (V 58 S) →
    Estimate f (V 59 S) 512 32
  count15 f d h k w b l y = T.rec T.squash₁
    (λ t → Chosen.count15 t f d h k w b l y) exists₁₂

  reduced : (j : ℕ) → j ≤ 18 → Binary.Reduced (V (14 + (j + 32)) S)
  reduced j h x e p = T.rec (Op.is-set (V (14 + (j + 32)) S) _ _)
    (λ t → Chosen.reduced t j h x e p) exists₁₂

  count16 : {D : Group₀} (f : GroupHom (V 61 S) D) → Separated f → ImageBound 8 (fst f)
  count16 f d l u = T.rec T.squash₁ (λ t → Chosen.count t 15 (4 , refl) f d l u) exists₁₂

  count17 : {D : Group₀} (f : GroupHom (V 62 S) D) → Separated f → ImageBound 128 (fst f)
  count17 f d l u = T.rec T.squash₁ (λ t → Chosen.count t 16 (3 , refl) f d l u) exists₁₂

  count18 : {D : Group₀} (f : GroupHom (V 63 S) D) → Separated f → ImageBound 64 (fst f)
  count18 f d l u = T.rec T.squash₁ (λ t → Chosen.count t 17 (2 , refl) f d l u) exists₁₂

  count19 : {D : Group₀} (f : GroupHom (V 64 S) D) → Separated f → ImageBound 16 (fst f)
  count19 f d l u = T.rec T.squash₁ (λ t → Chosen.count t 18 (1 , refl) f d l u) exists₁₂

  count20 : {D : Group₀} (f : GroupHom (V 65 S) D) → Separated f → ImageBound 8 (fst f)
  count20 f d l u = T.rec T.squash₁ (λ t → Chosen.count t 19 (0 , refl) f d l u) exists₁₂
