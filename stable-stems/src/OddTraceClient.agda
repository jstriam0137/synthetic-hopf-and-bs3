{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddTraceClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; propBiimpl→Equiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import BS3OctonionicProjection using (projection)
open import BS3OctonionicLaw using (test)
import CofiberLoopPower
import OctonionicMixed as Mixed
import OctonionicDiamonds as Diamond
open import OctonionicRotation using (module Normal)
open Normal public using (commutator; coordinates)

module P = CofiberLoopPower.On 14 (S₊∙ 8) projection

module On (k : ℕ) where
  module M = Mixed.On k
  module D = Diamond.On k
  open D public using (rotation)

  -- The mixed loops and the signed trace give interchangeable tests.
  from-mixed : M.Test → D.Test
  from-mixed h = D.reduce (M.restore h)

  to-mixed : D.Test → M.Test
  to-mixed h = M.reduce (D.restore h)

  contraction : P.Null k ≃ T.∥ ((a b c d : S₊ 3) → rotation a b c d ≡ refl) ∥₁
  contraction = compEquiv (test k)
    (propBiimpl→Equiv T.squash₁ T.squash₁ (T.map D.reduce) (T.map D.restore))

at-three : P.Null 80 ≃ T.∥ Diamond.On.Test 80 ∥₁
at-three = On.contraction 80

at-five : P.Null 48 ≃ T.∥ Diamond.On.Test 48 ∥₁
at-five = On.contraction 48
