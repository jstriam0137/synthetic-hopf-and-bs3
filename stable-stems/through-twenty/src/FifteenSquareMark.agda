{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSquareMark where

-- The explicit half stabilizes to the marked product σ². The
-- dichotomy for seventh-stem products removes all orientation choices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr; isProp⊎)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc; rUnitℤ·)
open import StableStems.TwoValues using (module Pair; module Cyclic)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.Range using (module Stem)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
import MarkedSigmaSquare as Product
open import StablePrecomposition using (module StableRight)
open import HopfLiftDesuspension using (suspend-composite-at)
import HopfKernel.Brunerie as W
import SquareOrder
open import WhiteheadHalfFifteen public using (half; G; square; twice)
open import WhiteheadHalfFifteen using (factors; outer; inner)
open ST using (∣_∣₂)

module Critical = W.Critical 13
open Critical public using (E; suspension-onto; square-suspends-to-zero)
Stable = Stem.G 14 0
Live = square ≡ 1π' 29 → Empty.⊥

private
  module A = GroupStr (snd G)
  module B = GroupTheory G
  module U = Cyclic 238 (seventh-stem 7) ∣ σ 7 ∣₂ (seventh-stem-at-one 7)
  module V = Cyclic 238 (seventh-stem 14) ∣ σ 14 ∣₂ (seventh-stem-at-one 14)
  module R = Pair Stable Product.value Product.twice-σ²

  abstract
    dichotomy : (a : Stem.Representative 7 7) (b : Stem.Representative 7 14) → R.Either ∣ a ∘∙ b ∣₂
    dichotomy a b = subst R.Either (sym formula) (R.scale (V.coefficient ∣ b ∣₂) _ (R.times (U.coefficient ∣ a ∣₂)))
      where
      post : GroupHom (Stem.G 7 14) Stable
      post = π'∘∙Hom 29 a
      pre : GroupHom (Stem.G 7 7) Stable
      pre = StableRight.precompose 7 14 (σ 14) (S₊∙ 16)
      formula : ∣ a ∘∙ b ∣₂ ≡ pos (V.coefficient ∣ b ∣₂) ℤ[ Stable ]·
        (pos (U.coefficient ∣ a ∣₂) ℤ[ Stable ]· Product.value)
      formula = cong (fst post) (V.expand ∣ b ∣₂) ∙ homPresℤ· post ∣ σ 14 ∣₂ (pos (V.coefficient ∣ b ∣₂))
        ∙ cong (pos (V.coefficient ∣ b ∣₂) ℤ[ Stable ]·_)
          (cong (fst pre) (U.expand ∣ a ∣₂) ∙ homPresℤ· pre ∣ σ 7 ∣₂ (pos (U.coefficient ∣ a ∣₂))
            ∙ cong (pos (U.coefficient ∣ a ∣₂) ℤ[ Stable ]·_) Product.marked-product)

abstract
  twice-square : pos 2 ℤ[ G ]· square ≡ A.1g
  twice-square = SquareOrder.OddSquare.On.twice 12 98 refl

  alternatives : R.Either (fst E half)
  alternatives = subst R.Either
    (sym (cong ∣_∣₂ (suspend-composite-at 21 28 outer inner)) ∙ cong (fst E) factors)
    (dichotomy (suspMap 21 outer) (suspMap 28 inner))

private
  module I = Pair G square twice-square

  abstract
    multiple : (z : ℤ) → I.Either (z ℤ[ G ]· square)
    multiple (pos n) = I.times n
    multiple (negsuc n) with I.times (suc n)
    ... | inl p = inl (ℤ·-negsuc G n square ∙ cong A.inv p ∙ B.inv1g)
    ... | inr p = inr (ℤ·-negsuc G n square ∙ cong A.inv p ∙ sym (B.invUniqueR {g = square} {h = square} I.square))

module At (live : Live) where
  abstract
    kernel : (x : fst G) → isInKer E x → (x ≡ A.1g) ⊎ (x ≡ square)
    kernel x p = T.rec (isProp⊎ (A.is-set _ _) (A.is-set _ _) (λ a b → live (sym b ∙ a)))
      (λ { (z , e) → subst I.Either e (multiple z) }) (Critical.kernel→multiple x p)

    nonzero : isInKer E half → Empty.⊥
    nonzero p = live (sym twice ∙ Sum.rec
      (λ q → cong (pos 2 ℤ[ G ]·_) q ∙ rUnitℤ· G (pos 2))
      (λ q → cong (pos 2 ℤ[ G ]·_) q ∙ twice-square) (kernel half p))

    mark : fst E half ≡ Product.value
    mark = Sum.rec (λ p → Empty.rec (nonzero p)) (λ q → q) alternatives
