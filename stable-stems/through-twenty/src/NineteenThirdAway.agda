{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenThirdAway where

-- For p prime to 2, 3, 5 and 11 only the seven-incidence pair
-- needs inspection. Its two Moore groups in this range vanish.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; _+_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import StemSeven.TorsionTransfer using (Inverse; compose)
open import MooreUnitLayers using (module By)
open import RelativeMultiple using (Divisible)
open import PrimaryVanishing using (Free)
open import ElevenIncidence using (Model; module On; stages)
open import ElevenCircleLayer using (G; module At)
open import SeventhMooreGaps using (module Seven; twenty)
import TenIncidence as Ten
import CircleSevenTransfer
import CircleBounds
import BoundedDivision
import DivisionRange

module D = CircleBounds.At 18

private
  module Bound (s : Model) where
    open Model s using (previous; a₂₁; pointed)
    open Ten.Model previous using (a₁₉; a₂₀)
    open At s using (t; a₁₈)
    abstract
      exponent : D.Finite
      exponent = D.factor (On.read s) (isConnectedFunSubtr 22 1 (On.read s) (On.connected s))
        (D.D.next 18 10 a₂₀ a₂₁ pointed
          (D.D.next 16 9 a₁₈ a₁₉ (Ten.Model.pointed previous) (D.NineStages.stages t)))

abstract
  exponent : T.∥ D.Finite ∥₁
  exponent = T.map Bound.exponent stages

-- The final two attaching maps are units whenever 10 and 11 are.
-- The same comparison works for both upper degrees of this skeleton.
module Supported (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5)
    (k : Inverse p 11) (s : Model) where
  open At s using (t; X; module B₁₀; module B₁₁; module A₁₀; module A₁₁)
  private module R = CircleSevenTransfer.At p u v w t using (module In; module J)
  f = B₁₁.f ∘ B₁₀.f
  Y : Pointed₀
  Y = X , f (pt R.J.Seven.U)
  abstract
    lift : (n : ℕ) → isContr (π' (4 + n) Seven.Y) → isContr (π' (5 + n) Seven.Y) →
      Divisible p (π'Gr (4 + n) Y)
    lift n low high = R.In.next n low high {B = Y} (f , refl) (isConnectedSubtr 3 1 A₁₁.next)
      (isConnectedFunSubtr 4 1 f (isConnectedComp B₁₁.f B₁₀.f 5 A₁₁.connected A₁₀.connected))
      (By.combine p B₁₀.f B₁₁.f (B₁₀.unit p (compose {m = 2} {n = 5} u w)) (B₁₁.unit p k))

module For (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5) (k : Inverse p 11)
    (gap : isContr (π' 21 Seven.Y)) where
  private
    module Layer (s : Model) where
      open Supported p u v w k s using (Y; lift)
      abstract
        divide : Divisible p G
        divide = DivisionRange.along p (At.read s (pt Y)) (lift 16 twenty gap)

  abstract
    divide : Divisible p G
    divide x = T.rec T.squash₁ (λ s → Layer.divide s x) stages

    free : Free p G
    free x t = T.rec (S.squash₂ _ _) (λ { (d , h) → BoundedDivision.On.cancel p G divide d h x t }) exponent
