{-# OPTIONS --safe --cubical --guardedness #-}
module InvolutiveLift where

-- Passing down a surjection whose kernel has exponent two can
-- lose at most one step of an observed tower of successive doubles.
open import Cubical.Foundations.Prelude hiding (lift)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import StemSeven.TorsionTransfer using (Comm)
open import DyadicPowers using (module Op)
open import DivisibleKernel using (Divides; module Compare; module Along)
open import DyadicPowers using (dyadic; module At)
open IsGroupHom

module AlongMap {X Y G : Group₀} (c : Comm X) (p : GroupHom X Y) (f : GroupHom Y G)
  (d : Divides f) (onto : isSurjective p)
  (two : (z : fst X) → isInKer p z → Op.twice X z ≡ Op.1g X) where
  module A = At (Group→AbGroup X c)
  module B = GroupStr (snd Y)
  private
    module V = Along p f d (λ y → onto (Op.twice Y y))
    module C = Compare p (A.mul 1) two

  abstract
    lift : (x : fst X) → isInKer V.g (Op.twice X x) → isInIm (A.mul 3) (dyadic X 2 x)
    lift x h = T.rec T.squash₁ (λ { (v , k , a) → T.map
      (λ { (w , _ , b) → w , C.equal (dyadic X 2 w) (Op.twice X x)
        (pres· (snd p) (Op.twice X w) (Op.twice X w) ∙ cong (Op.twice Y) b
          ∙ sym (pres· (snd p) v v) ∙ a) }) (V.lift-half v k) }) (V.lift-half (Op.twice X x) h)
