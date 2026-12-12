{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.SixthProducts where

-- The two maps in a factorization S¹⁴ → S¹¹ → S⁸ both belong to
-- the third stable stem. Their product depends only on the two
-- coordinates mod 2. In particular every such class is 0 or ν².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (suspFun)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
import StemSeven.EtaPre as Pre
import StableStems.Range as Range
import StableStems.Third as Third
open import StableStems.TwoValues using (module Cyclic; module Pair)
open import JoinCompositionClass using (mark-path)
open import CayleyDicksonNuSquare using (ν²; twice-ν²)

G = Range.Stem.G 6 0
square : fst G
square = ST.∣ ν² ∣₂
module Values = Pair G square twice-ν²

private
  module R = Range.Stem 3
  module Coordinate (k : ℕ) = Cyclic 22 (Third.third-stem k)
    ST.∣ Third.generator k ∣₂ (Third.third-stem-at-one k)

  -- Library suspension sends the south pole to the north pole. The
  -- self-join comparison uses ordinary suspensions, preserving both poles.
  raw : (k : ℕ) → S₊ (suc (R.index k)) → S₊ (R.dimension k)
  raw zero = fst (Third.generator 0)
  raw (suc k) = suspFun (raw k)

  abstract
    ordinary : (k : ℕ) → fst (Third.generator k) ≡ raw k
    ordinary zero = refl
    ordinary (suc k) = sym (cong fst (Pre.With.to-normal (Third.generator k)))
      ∙ cong suspFun (ordinary k)

  pre = Pre.With.At.by (Third.generator 5) (S₊∙ 8)

abstract
  marked-product : ST.∣ Third.generator 3 ∘∙ Third.generator 6 ∣₂ ≡ square
  marked-product = mark-path 12 5 (Third.generator 3 ∘∙ Third.generator 6) ν²
    (λ i x → ordinary 3 i (ordinary 6 i x))

left-coordinate : R.Representative 3 → ℕ
left-coordinate a = Coordinate.coefficient 3 ST.∣ a ∣₂

right-coordinate : R.Representative 6 → ℕ
right-coordinate b = Coordinate.coefficient 6 ST.∣ b ∣₂

abstract
  formula : (a : R.Representative 3) (b : R.Representative 6) →
    ST.∣ a ∘∙ b ∣₂ ≡ pos (right-coordinate b) ℤ[ G ]· (pos (left-coordinate a) ℤ[ G ]· square)
  formula a b = cong (fst post) (Coordinate.expand 6 ST.∣ b ∣₂)
    ∙ homPresℤ· post ST.∣ Third.generator 6 ∣₂ (pos (right-coordinate b))
    ∙ cong (pos (right-coordinate b) ℤ[ G ]·_)
      (cong (fst pre) (Coordinate.expand 3 ST.∣ a ∣₂)
      ∙ homPresℤ· pre ST.∣ Third.generator 3 ∣₂ (pos (left-coordinate a))
      ∙ cong (pos (left-coordinate a) ℤ[ G ]·_) marked-product)
    where
    post : GroupHom (R.G 6) G
    post = π'∘∙Hom 13 a

  dichotomy : (a : R.Representative 3) (b : R.Representative 6) → Values.Either ST.∣ a ∘∙ b ∣₂
  dichotomy a b = subst Values.Either (sym (formula a b))
    (Values.scale (right-coordinate b) _ (Values.times (left-coordinate a)))
