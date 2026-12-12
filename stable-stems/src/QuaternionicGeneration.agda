{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module QuaternionicGeneration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Exact using (im∈ker; ker∈im)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import HopfKernel.Brunerie as B
import HopfStable.Quaternionic as Hopf
open import ImageGeneration

module Construction (e : S₊ 3) (raw : S₊ 3 → S₊ 3 → S₊ 3)
                    (left : isEquiv (raw e)) (right : isEquiv (λ x → raw x e)) where
  module Q = Hopf.Construction e raw left right
  module W = B.Quaternionic

  whitehead-column : ℤ → fst W.G
  whitehead-column z = z ℤ[ W.G ]· W.square

  -- This is a question about the actual connecting map into π₆ of the fibre.
  BoundaryGenerates = Onto (λ z → fst Q.connecting7 (whitehead-column z))
  HopfGenerates = isSurjective Q.suspended-degree-to-hopf

  boundary-to-stem : BoundaryGenerates → HopfGenerates
  boundary-to-stem = onto-from-other-column Q.connecting7 W.E (fst Q.degree-to-hopf) whitehead-column
    W.suspension-onto (λ u → ker∈im (Q.integer-exact-at-pi7S4 u))
    (λ z → W.multiple→kernel (whitehead-column z) T.∣ z , refl ∣₁)

  stem-to-boundary : HopfGenerates → BoundaryGenerates
  stem-to-boundary = onto-from-other-column W.E Q.connecting7 whitehead-column (fst Q.degree-to-hopf)
    Q.connecting7-surjective W.kernel→multiple
    (λ z → im∈ker (Q.integer-exact-at-pi7S4 (fst Q.degree-to-hopf z)) T.∣ z , refl ∣₁)
