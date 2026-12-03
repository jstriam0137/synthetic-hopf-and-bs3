{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.WhiteheadRelativeCorner where

-- The genuine relative target in the Leibniz calculation. The corner
-- maps into the actual pushout latching space, by its left arm or by
-- its right arm and the full pointed pushout glue. The further lift
-- into a higher Whitehead cover exists by the corner connectivity.

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import HopfInvariantOne.Serre.WhiteheadIntervalPairing as Interval
import HopfInvariantOne.Serre.WhiteheadFunctor as Functor
import HopfInvariantOne.Serre.WhiteheadIntervalLoops as Intervals
import HopfInvariantOne.Serre.StrictPointedMaps as Strict
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fibers

module Construction {ℓ : Level} (A B C : Pointed ℓ) (μ : (A ⋀∙ B) →∙ C)
  (p₀ p₁ q₀ q₁ : ℕ) (p-range : p₀ ≤ p₁) (q-range : q₀ ≤ q₁)
  (k₀ k₁ : ℕ) (target-range : k₀ ≤ k₁)
  (ambient-bound : k₀ ≤ suc p₀ + suc q₀)
  (left-bound : k₁ ≤ suc p₁ + suc q₀)
  (right-bound : k₁ ≤ suc p₀ + suc q₁)
  (k₂ : ℕ) (next-range : k₁ ≤ k₂) (corner-bound : k₂ ≤ suc p₁ + suc q₁) where

  module I = Interval.Construction A B C μ p₀ p₁ q₀ q₁ p-range q-range
    k₀ k₁ target-range ambient-bound left-bound right-bound
  module P = I.P
  module Target = Intervals.Construction C k₁ k₂ next-range

  corner : I.Corner →∙ I.Latching
  corner = I.U.left ∘∙ I.to-left

  corner-right : corner ≡ I.U.right ∘∙ I.to-right
  corner-right = I.U.glue

  module Left = Fibers.Square I.to-left corner (idfun∙ I.Corner) I.U.left
    (sym (∘∙-idˡ corner))
  module Right = Fibers.Square I.to-right corner (idfun∙ I.Corner) I.U.right
    (sym corner-right ∙ sym (∘∙-idˡ corner))

  lift : I.Corner →∙ P.WC.Cover k₂
  lift = P.pairing p₁ q₁ k₂ corner-bound
  drop : P.WC.Cover k₂ →∙ P.WC.Cover k₁
  drop = I.LC.lower k₁ k₂ next-range

  projected-lift : P.WC.projection k₁ ∘∙ (drop ∘∙ lift) ≡ P.base p₁ q₁
  projected-lift = sym (∘∙-assoc (P.WC.projection k₁) drop lift)
    ∙ cong (_∘∙ lift) (I.LC.projection k₁ k₂ next-range)
    ∙ P.pairing-projection p₁ q₁ k₂ corner-bound

  base-through-left : P.base p₁ q₀ ∘∙ I.to-left ≡ P.base p₁ q₁
  base-through-left = Strict.precompose-comparison {A = I.Corner} {C = C}
      (I.to-left .fst) (P.base p₁ q₀)
    ∙ Strict.smash-precompose {A = P.WA.Cover (suc p₁)} {B = P.WB.Cover (suc q₁)}
        (λ x → x) (I.LB.lower (suc q₀) (suc q₁) (suc-≤-suc q-range) .fst)
        (P.WA.projection (suc p₁) .fst) (P.WB.projection (suc q₀) .fst) μ

  projected-restriction : P.WC.projection k₁ ∘∙ (I.relative-pairing ∘∙ corner) ≡ P.base p₁ q₁
  projected-restriction = cong (P.WC.projection k₁ ∘∙_)
      (sym (∘∙-assoc I.relative-pairing I.U.left I.to-left)
        ∙ cong (_∘∙ I.to-left) I.left-computation)
    ∙ sym (∘∙-assoc (P.WC.projection k₁) (P.pairing p₁ q₀ k₁ left-bound) I.to-left)
    ∙ cong (_∘∙ I.to-left) (P.pairing-projection p₁ q₀ k₁ left-bound)
    ∙ base-through-left

  abstract
    corner-lift-square : I.relative-pairing ∘∙ corner ≡ drop ∘∙ lift
    corner-lift-square = Functor.Universal.projection-detects I.Corner C k₁
      (P.domain-connected p₁ q₁ k₁ (≤-trans next-range corner-bound)) _ _
      (projected-restriction ∙ sym projected-lift)

  module Induced = Fibers.Square corner drop lift I.relative-pairing corner-lift-square

  -- This is the actual step that moves the absolute boundary into the
  -- next relative group. Omitting it would assert a stronger, generally
  -- unjustified, absolute Leibniz splitting.
  relative-boundary-square : Induced.on-fiber ∘∙ Fibers.boundary corner
    ≡ Fibers.boundary drop ∘∙ Ω→ I.relative-pairing
  relative-boundary-square = Induced.boundary-square Target.interval-homogeneous
