{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenOdd where

-- The only possible odd summand in the eighteenth stable stem
-- was at three. Its unstable source on S⁹ dies on S¹¹.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StableStems.Range using (module Stem)
open import StableInduction using (V)
open import PrimaryVanishing using (Free)
open import OddTorsionTest using (module At)
open import HigherBinary using (module Stem18)
open import EighteenGenerated using (generated)
open import EighteenNinthLine using (image)
import EighteenNinthImage as I
import EighteenAway
import EighteenFive
import OddRemoval

module R = Stem 18 using (G)
module Three = I.From image using (stable)
private module A = OddRemoval.For (V 18) 6 using (kill)

abstract
  eleven : (r : ℕ) → Free (suc (2 · r)) (π'Gr 28 (S₊∙ 11))
  eleven = At.vanish _ EighteenAway.At.eleven (I.eleven image) EighteenFive.eleven

  stable : (k r : ℕ) → Free (suc (2 · r)) (R.G k)
  stable k = At.vanish _ (λ p u v w → EighteenAway.At.stable p u v w k)
    (Three.stable k) (EighteenFive.stable k)

  trivial : isProp (fst Stem18.L)
  trivial (x , u) (y , v) = Σ≡Prop (λ _ → T.squash₁)
    (T.rec2 (S.squash₂ _ _) (λ { (a , t) (b , s) →
      sym t ∙ A.kill generated Stem18.halves (stable 0) a
        ∙ sym (A.kill generated Stem18.halves (stable 0) b) ∙ s }) u v)
