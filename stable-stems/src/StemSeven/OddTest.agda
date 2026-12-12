{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.OddTest where

-- At most three odd operations exist in degree twelve. Thus it suffices
-- to detect the composite with mod-three input on a single space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.ZCohomology.Base
open import StemSeven.ReducedPower using (ThreeLaw; additive₃)
open import StemSeven.TwelfthCoefficient using (agreement; comparison)
open import StemSeven.JamesAdemCube using (cube)
open import StemSeven.OddPlane using (Low)
open import StemSeven.JamesThirdCell using (Nonzero)
import StemSeven.PowerOdd as O
import StemSeven.OddPair as A
import StemSeven.SecondPower as S
import StemSeven.PointedPowerTest as P
import StemSeven.ReducedPowerTest as R

module On (h : ThreeLaw) where
  module D = O.On h
  module B = A.For O.left D.right
  Live = B.P.live
  private
    solve : B.P.Multiple → P.On.FibreLaw h
    solve (inl p) = P.On.factor h (λ _ → invEq comparison refl)
      (λ x → sym (agreement (cube x)) ∙ cong (invEq comparison) (p x))
    solve (inr (inl p)) = S.On.fibre h (D.positive p)
    solve (inr (inr p)) = S.On.fibre h (D.negative p)
  abstract
    class : Low → Live → PT.∥ R.Null h ∥₁
    class low live = PT.map (λ m → P.On.to-null h (solve m))
      (B.multiple low O.left-sign D.right-sign live)

Test : Type₀
Test = PT.∥ Σ[ h ∈ ThreeLaw ] On.Live h ∥₁

abstract
  nonzero : Low → Test → Nonzero
  nonzero low t = R.nonzero (PT.rec PT.squash₁
    (λ { (h , p) → PT.map (h ,_) (On.class h low p) }) t)

  uniform : Low → ((h : ThreeLaw) → On.Live h) → Nonzero
  uniform low live = nonzero low (PT.map (λ h → h , live h) additive₃)
