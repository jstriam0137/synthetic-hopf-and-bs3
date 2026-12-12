{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BS3AtFive where

-- The specified octonionic projection has nonzero five-primary
-- component. A hypothetical vanishing makes its polarized
-- comparison contradict the projective-line obstruction.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (isSetℕ)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Stable using (K; stabilize)
open import StemSeven.FourthStem using (eta-onto)
open import StemSeven.ProjectiveFour using (Result)
import StemSeven.FifthWitness as Fifth
open import BS3OctonionicProjection using (projection)
import BS3Cross as X
import HigherLoopFive as Five
open import StableLine using (Reject)
open import LineAxes using (quad-chart)
open import LineSuspensions using (circle-chart)
open import JoinCross using (derive)
import LineFiveProduct as Product

private
  σ = stabilize projection

  abstract
    reject : Reject
    reject n = T.rec (isSetℕ _ _) λ { (g , h) → Five.divides n g h }

    impossible : Result → X.Result 768 → ⊥
    impossible w x = let c , k , q = derive circle-chart quad-chart 768 x in
      Product.On.impossible w c reject k q

abstract
  at-five : ¬ (pos 48 ℤ[ K ]· σ ≡ GroupStr.1g (snd K))
  at-five p = T.rec isProp⊥ (λ w → T.rec isProp⊥ (impossible w) (X.five p))
    (Fifth.On.build eta-onto)
