{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenEighthImage where

-- The two lower images that enter the calculation on S⁹
-- are divisible by 3. This works after arbitrary postcomposition.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import StemSeven.TorsionTransfer using (Comm)
open import ThreeByThree using (send)
open import EighteenEightBound using (A₉; c₉)
open import EighteenSeventhDouble using (raise)
open import EighteenFifthDouble using (image)
open import FifthRimTransfer using (E²)
open import EightLetterComparison using (extension)
import EighteenNinthCubic
import EighteenNinthEntrance as Entry
import EighteenSeventhDouble as D
open IsGroupHom

module To {U : Group₀} (c : Comm U) (r : GroupHom A₉ U) where
  module A = D.To c r
  private
    f = compGroupHom raise r
    module X = GroupStr (snd U)

  abstract
    bottom : A.Bottom
    bottom x = A.D.drop 8 2 5 refl _ T.∣ X.1g , pres1 (snd A.D.P)
      ∙ sym (send {n = 8} f _ (image x)) ∣₁

    seventh : A.Test
    seventh = A.divide bottom

    eighth : (x : fst EighteenEightBound.A₈) → A.D.Has (fst r (fst Entry.E x))
    eighth x = T.rec T.squash₁ (λ { (h , p) →
      EighteenNinthCubic.At.To.from-eight h p c r bottom x }) extension

module Here = To c₉ (idGroupHom {G = A₉})
