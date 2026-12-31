{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenNineOnto where

-- The previous suspension has source of order sixteen and at
-- most four values. Its boundary, out of the four-element eighth
-- stem, is injective. Hence H₁₀ vanishes in the next degree.
open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (EquivPresDiscrete)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Sigma using (discreteΣ)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import NineLetterFibre using (James; Agreement; extension; module On)
open import SeventeenNineKernel using (E₉)
import SeventeenNineKernel as Next
import SixteenNineExact as Old
import SixteenMiddle as Previous
import CrowdedBoundary

private
  module Test = CrowdedBoundary.FromImage Old.E₉ {m = 4} Previous.sixteen-elements
    (EquivPresDiscrete (fst Previous.twenty-six-ten) (discreteΣ discreteFin (λ _ → discreteFin)))
    Previous.suspension-bound using (injective)

module At (h : James) (a : Agreement h) where
  module M = On h a using (module Next; boundary; previous)
  abstract
    injective : isInjective M.boundary
    injective = Test.injective M.boundary M.previous 3 (3 , refl) Previous.eighth-bound

    covers : isSurjective E₉
    covers y = Next.On.Exact.exact h a y (injective _ (M.Next.following y))

abstract
  onto : isSurjective E₉
  onto y = T.rec T.squash₁ (λ { (h , p) → At.covers h p y }) extension
