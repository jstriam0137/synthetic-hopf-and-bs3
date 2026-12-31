{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TenthCircleBounds where

-- The exponent is left unevaluated. Only its positivity enters
-- the deduction that divisibility implies torsion-freeness.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import PrimaryVanishing using (Free)
open import RelativeMultiple using (Divisible)
open import TenIncidence using (Model; module On; stages)
import NineIncidence as Nine
import CircleBounds
import BoundedDivision

private
  module A (n : ℕ) (s : Model) where
    open Model s
    open CircleBounds.At n
    abstract
      bound : D.Stage (On.X s)
      bound = D.next 16 9 (Nine.Model.a₁₈ previous) a₁₉ pointed (NineStages.stages previous)

module Twenty where
  open CircleBounds.At 16 using (G; Finite; factor) public

  abstract
    exponent : T.∥ Finite ∥₁
    exponent = T.map (λ s → factor (On.read s)
      (isConnectedFunSubtr 20 1 (On.read s) (On.connected s)) (A.bound 16 s)) stages

    cancel : (p : ℕ) → Divisible p G → Free p G
    cancel p q x t = T.rec (S.squash₂ _ _) (λ { (d , k) → BoundedDivision.On.cancel p G q d k x t }) exponent

module TwentyOne where
  open CircleBounds.At 17 using (G; Finite; factor) public

  abstract
    exponent : T.∥ Finite ∥₁
    exponent = T.map (λ s → factor (On.read s) (On.connected s) (A.bound 17 s)) stages

    cancel : (p : ℕ) → Divisible p G → Free p G
    cancel p q x t = T.rec (S.squash₂ _ _) (λ { (d , k) → BoundedDivision.On.cancel p G q d k x t }) exponent
