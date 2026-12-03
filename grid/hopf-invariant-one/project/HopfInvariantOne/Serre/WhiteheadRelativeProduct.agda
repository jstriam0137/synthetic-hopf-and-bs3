{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.WhiteheadRelativeProduct where

-- The genuine relative product at the level of spaces for actual
-- Whitehead intervals. Its source is the suspension of the smash of
-- the two actual interval fibers. Both the relative cross-product map
-- and the target interval pairing have already been constructed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_)
open import Cubical.HITs.Susp.Base using (Susp∙)
import Cubical.HITs.Join.Base as Join
import HopfInvariantOne.Serre.WhiteheadIntervalPairing as Interval
import HopfInvariantOne.Serre.SmashRelativeJoin as Cross
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fibers

module Construction {ℓ : Level} (A B C : Pointed ℓ) (μ : (A ⋀∙ B) →∙ C)
  (p₀ p₁ q₀ q₁ : ℕ) (p-range : p₀ ≤ p₁) (q-range : q₀ ≤ q₁)
  (k₀ k₁ : ℕ) (target-range : k₀ ≤ k₁)
  (ambient-bound : k₀ ≤ suc p₀ + suc q₀)
  (left-bound : k₁ ≤ suc p₁ + suc q₀)
  (right-bound : k₁ ≤ suc p₀ + suc q₁) where

  module I = Interval.Construction A B C μ p₀ p₁ q₀ q₁ p-range q-range k₀ k₁
    target-range ambient-bound left-bound right-bound
  module J = Cross.Construction (I.LA.W.Cover (suc p₁)) (I.LB.W.Cover (suc q₁))
    (I.LA.lower (suc p₀) (suc p₁) (suc-≤-suc p-range) .fst)
    (I.LB.lower (suc q₀) (suc q₁) (suc-≤-suc q-range) .fst)

  Target : Pointed ℓ
  Target = fiber∙ (I.LC.lower k₀ k₁ target-range)

  join-product : Join.join∙ J.FiberF J.FiberG →∙ Target
  join-product = I.Relative.on-fiber ∘∙ J.join-to-relative

  suspended-product : Susp∙ (J.FiberF ⋀ J.FiberG) →∙ Target
  suspended-product = I.Relative.on-fiber ∘∙ J.suspension-smash-to-relative

  projection-square : Fibers.projection (I.LC.lower k₀ k₁ target-range) ∘∙ join-product
    ≡ I.relative-pairing ∘∙
      (J.source-change ∘∙ (Fibers.projection J.rebased-attachment ∘∙ J.join-to-rebased-fiber))
  projection-square =
    sym (∘∙-assoc (Fibers.projection (I.LC.lower k₀ k₁ target-range))
      I.Relative.on-fiber J.join-to-relative)
    ∙ cong (_∘∙ J.join-to-relative) I.Relative.projection-square
    ∙ ∘∙-assoc I.relative-pairing (Fibers.projection I.attachment) J.join-to-relative
    ∙ cong (I.relative-pairing ∘∙_) J.projection-square

  -- These are the actual normalized loop-boundary equations for the
  -- underlying interval arrow square. No Leibniz formula on products
  -- or on spectral-sequence pages is assumed by this declaration.
  module LoopBoundary (n : ℕ) = I.LoopedRelative n
