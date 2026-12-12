{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BS3AtThree where

-- The stabilized BS³ projection has nonzero three-primary component.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Stable using (K)
open import BS3Seventh using (σ)
open import ThreeContradiction using (impossible; residue)
import BS3Cross as X
import JoinConvert as J

abstract
  exclude : X.Result 1280 → ⊥
  exclude v = impossible 1280 residue (J.g 1280 v) J.f (J.base 1280 v) J.r J.q J.two

  at-three : ¬ (pos 80 ℤ[ K ]· σ ≡ GroupStr.1g (snd K))
  at-three h = T.rec isProp⊥ exclude (X.three h)
