{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenFifthHeight where

-- Of the 64 involutions on S⁴, at most 16 project to zero.
-- Hence the binary group on S⁵ has order 16 and at least four
-- involutions, so no element has order sixteen.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _^_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
open import PrimeTransfer using (Reduced)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import FiveJames using (extension)
open import BinaryBounds using (Upper)
open import DyadicScale using (doubles)
open import NineteenFourthLower using (A₅; c₄; c₅; E₄; five; module On)
open import NineteenFourthBottom using (involutions)
import BinaryLevelStep
import BinaryInvolutions as I
import BinarySaturation as Sat

private
  module V = BinaryLevelStep.At c₄ c₅ E₄ (trivGroupHom {H = A₅}) (λ _ → refl)
    16 4 1 (BinaryLevelStep.unit A₅) using (involutions)

module Given (upper : Upper {A₅} 16 c₅) where
  private
    size = Sat.At.size c₅ 16 upper five
    abstract
      bits : I.Along.Involutions {A₅} c₅ 4
      bits = T.rec T.squash₁ (λ { (h , p) →
        V.involutions 16 size (On.bound h p 1) T.∣ involutions ∣₁ }) extension

      exponent : I.Along.Exponent {A₅} c₅
      exponent = I.height c₅ 2 4 (1 , refl) size bits

  abstract
    period : (k : ℕ) (x : fst A₅) → Period (2 ^ k) A₅ x → Period 8 A₅ x
    period k x t = exponent (x , T.∣ k , doubles A₅ k x ∙ t ∣₁)

    reduced : Reduced 8 A₅
    reduced x p = period 6 x (multiply A₅ x 8 8 ∙ p)
