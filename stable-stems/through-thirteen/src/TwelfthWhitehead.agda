{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthWhitehead where

-- A single nonzero Sq² on Ω³S¹³ would settle the upper obstruction.
-- This is a sufficient condition. The comparison with the cone of
-- the Whitehead square itself goes in both directions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import TripleLoopSquare using (Detected; module At)
import WhiteheadSquareTest as Cone
import WhiteheadReadout as W
import TwelfthSection
import TwelfthLower
import TwelfthStem
import TwelfthUpper
import TwelfthStabilization
open TwelfthLower.Middle using (A₇)
open TwelfthStem.Bounds using (Nonzero)
open TwelfthUpper.Diagram using (Stable)

Witness = Detected 20 2 (Ω (Ω (Ω (S₊∙ 13))))
abstract
  restrict : Witness → Cone.Target
  restrict = At.detect 10 20 2 (11 , refl)

  extend : Cone.Target → Witness
  extend = At.extend 10 20 2 (12 , refl)

  comparison : T.∥ Witness ∥₁ ≡ T.∥ Cone.Target ∥₁
  comparison = hPropExt T.squash₁ T.squash₁ (T.map restrict) (T.map extend)

  nonzero : T.∥ Witness ∥₁ → Nonzero
  nonzero = T.rec (isPropΠ λ _ → Empty.isProp⊥) λ w → Cone.sufficient (restrict w)

module With (sq : T.∥ Witness ∥₁) where
  module Upper = TwelfthStabilization.With (nonzero sq)
  stable : GroupEquiv A₇ Stable
  stable = Upper.equivalence
  section : (k : ℕ) → GroupEquiv A₇ (TwelfthSection.At.G k)
  section k = TwelfthSection.At.equivalence k (nonzero sq)
  abstract
    lower-read : W.d₁₂ ≡ W.Lower.one
    lower-read = W.reads (nonzero sq)
    upper-read : W.d₁₃ ≡ W.Upper.one
    upper-read = W.top (nonzero sq)
    vanish : isContr (fst A₇) → isContr (fst Stable)
    vanish c = transport (sym TwelfthStem.criterion) (c , nonzero sq)
