{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.WhiteheadIntervalPairing where

-- A genuine relative pairing between two intervals of the actual
-- Whitehead towers. Its source is the literal pushout of the two
-- smash arms over their common corner. The lift is constructed from
-- the proved connectivity of that pushout; both arm computations and
-- the full pointed arrow square are proved below.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Homotopy.Connected using (isConnected)
open import HopfInvariantOne.Serre.SmashConnected using (connected-down)
open import HopfInvariantOne.Serre.PushoutConnected using (pushout-connected)
import HopfInvariantOne.Serre.WhiteheadPairing as Pairing
import HopfInvariantOne.Serre.WhiteheadLowering as Lowering
import HopfInvariantOne.Serre.WhiteheadFunctor as Functor
import HopfInvariantOne.Serre.ConnectedLiftCoherence as Lift
import HopfInvariantOne.Serre.StrictPointedMaps as Strict
import HopfInvariantOne.Serre.StrictSmashSquare as SmashSquare
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fibers
import HopfInvariantOne.Geometry.PointedPushout as Pushout
import HopfInvariantOne.Geometry.PointedPushoutNaturality as PushoutNaturality
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)

module Construction {ℓ : Level} (A B C : Pointed ℓ) (μ : (A ⋀∙ B) →∙ C)
  (p₀ p₁ q₀ q₁ : ℕ) (p-range : p₀ ≤ p₁) (q-range : q₀ ≤ q₁)
  (k₀ k₁ : ℕ) (target-range : k₀ ≤ k₁)
  (ambient-bound : k₀ ≤ suc p₀ + suc q₀)
  (left-bound : k₁ ≤ suc p₁ + suc q₀)
  (right-bound : k₁ ≤ suc p₀ + suc q₁) where

  module P = Pairing.Construction A B C μ
  module LA = Lowering.Construction A
  module LB = Lowering.Construction B
  module LC = Lowering.Construction C
  module S = SmashSquare.Construction
    {A = LA.W.Cover (suc p₁)} {B = LB.W.Cover (suc q₁)}
    (LA.lower (suc p₀) (suc p₁) (suc-≤-suc p-range) .fst)
    (LB.lower (suc q₀) (suc q₁) (suc-≤-suc q-range) .fst)

  Ambient = P.Domain p₀ q₀
  LeftArm = P.Domain p₁ q₀
  RightArm = P.Domain p₀ q₁
  Corner = P.Domain p₁ q₁

  to-left : Corner →∙ LeftArm
  to-left = S.vertical-before

  to-right : Corner →∙ RightArm
  to-right = S.horizontal-before

  from-left : LeftArm →∙ Ambient
  from-left = S.horizontal-after

  from-right : RightArm →∙ Ambient
  from-right = S.vertical-after

  module U = Pushout.Universal to-left to-right
  module N = PushoutNaturality.Construction to-left to-right

  Latching : Pointed ℓ
  Latching = U.P

  attachment-cocone : Pushout.Cocone to-left to-right Ambient
  attachment-cocone = from-left , from-right , S.pointed-square

  attachment : Latching →∙ Ambient
  attachment = U.rec Ambient attachment-cocone

  attachment-left : attachment ∘∙ U.left ≡ from-left
  attachment-left = N.rec-left Ambient attachment-cocone

  attachment-right : attachment ∘∙ U.right ≡ from-right
  attachment-right = N.rec-right Ambient attachment-cocone

  intersection-bound : k₁ ≤ suc p₁ + suc q₁
  intersection-bound = ≤-trans left-bound (≤-+-≤ (≤-refl {m = suc p₁}) (suc-≤-suc q-range))

  latching-connected : isConnected (suc k₁) (typ Latching)
  latching-connected = pushout-connected (to-left .fst) (to-right .fst) k₁
    (connected-down k₁ (suc k₁) ≤-sucℕ (P.domain-connected p₁ q₁ k₁ intersection-bound))
    (P.domain-connected p₁ q₀ k₁ left-bound)
    (P.domain-connected p₀ q₁ k₁ right-bound)

  base : Latching →∙ C
  base = Strict.precompose (attachment .fst) (P.base p₀ q₀)

  module Upper = Lift.Construction Latching C k₁ latching-connected
  module Lower = Lift.Construction Latching C k₀
    (connected-down (suc k₀) (suc k₁) (suc-≤-suc target-range) latching-connected)

  ambient-pairing : Ambient →∙ P.WC.Cover k₀
  ambient-pairing = P.pairing p₀ q₀ k₀ ambient-bound

  relative-pairing : Latching →∙ P.WC.Cover k₁
  relative-pairing = Upper.map base

  relative-projection : P.WC.projection k₁ ∘∙ relative-pairing ≡ base
  relative-projection = Upper.projection-square base

  normalized-square :
    Strict.postcompose relative-pairing (LC.lower k₀ k₁ target-range .fst)
      ≡ Strict.precompose (attachment .fst) ambient-pairing
  normalized-square = Lower.path _ _ refl

  arrow-square : LC.lower k₀ k₁ target-range ∘∙ relative-pairing
    ≡ ambient-pairing ∘∙ attachment
  arrow-square = Strict.postcompose-comparison relative-pairing (LC.lower k₀ k₁ target-range .fst)
    ∙ normalized-square
    ∙ sym (Strict.precompose-comparison (attachment .fst) ambient-pairing)

  base-left : P.base p₁ q₀ ≡ Strict.precompose (from-left .fst) (P.base p₀ q₀)
  base-left = sym (Strict.smash-precompose
    (LA.lower (suc p₀) (suc p₁) (suc-≤-suc p-range) .fst) (λ x → x)
    (P.WA.projection (suc p₀) .fst) (P.WB.projection (suc q₀) .fst) μ)

  base-right : P.base p₀ q₁ ≡ Strict.precompose (from-right .fst) (P.base p₀ q₀)
  base-right = sym (Strict.smash-precompose
    (λ x → x) (LB.lower (suc q₀) (suc q₁) (suc-≤-suc q-range) .fst)
    (P.WA.projection (suc p₀) .fst) (P.WB.projection (suc q₀) .fst) μ)

  base-on-left : base ∘∙ U.left ≡ P.base p₁ q₀
  base-on-left = cong (_∘∙ U.left)
      (sym (Strict.precompose-comparison (attachment .fst) (P.base p₀ q₀)))
    ∙ ∘∙-assoc (P.base p₀ q₀) attachment U.left
    ∙ cong (P.base p₀ q₀ ∘∙_) attachment-left
    ∙ Strict.precompose-comparison (from-left .fst) (P.base p₀ q₀)
    ∙ sym base-left

  base-on-right : base ∘∙ U.right ≡ P.base p₀ q₁
  base-on-right = cong (_∘∙ U.right)
      (sym (Strict.precompose-comparison (attachment .fst) (P.base p₀ q₀)))
    ∙ ∘∙-assoc (P.base p₀ q₀) attachment U.right
    ∙ cong (P.base p₀ q₀ ∘∙_) attachment-right
    ∙ Strict.precompose-comparison (from-right .fst) (P.base p₀ q₀)
    ∙ sym base-right

  left-computation : relative-pairing ∘∙ U.left ≡ P.pairing p₁ q₀ k₁ left-bound
  left-computation = Functor.Universal.projection-detects LeftArm C k₁
    (P.domain-connected p₁ q₀ k₁ left-bound) _ _
    (sym (∘∙-assoc (P.WC.projection k₁) relative-pairing U.left)
      ∙ cong (_∘∙ U.left) relative-projection ∙ base-on-left
      ∙ sym (P.pairing-projection p₁ q₀ k₁ left-bound))

  right-computation : relative-pairing ∘∙ U.right ≡ P.pairing p₀ q₁ k₁ right-bound
  right-computation = Functor.Universal.projection-detects RightArm C k₁
    (P.domain-connected p₀ q₁ k₁ right-bound) _ _
    (sym (∘∙-assoc (P.WC.projection k₁) relative-pairing U.right)
      ∙ cong (_∘∙ U.right) relative-projection ∙ base-on-right
      ∙ sym (P.pairing-projection p₀ q₁ k₁ right-bound))

  -- The actual relative homotopy map and its projection/boundary laws.
  -- The canonical relative cross product must still be composed into
  -- its source; a product on homotopy groups is not assumed here.
  module Relative = Fibers.Square attachment (LC.lower k₀ k₁ target-range)
    relative-pairing ambient-pairing (sym arrow-square)

  module LoopedRelative (n : ℕ) = Fibers.LoopedSquare attachment
    (LC.lower k₀ k₁ target-range) relative-pairing ambient-pairing (sym arrow-square) n
