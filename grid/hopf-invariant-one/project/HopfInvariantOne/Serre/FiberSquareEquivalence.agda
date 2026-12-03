{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.FiberSquareEquivalence where

-- The map on actual homotopy fibers of a pointed equivalence square is
-- an equivalence.  Its map is definitionally the one whose projection
-- and boundary naturality are proved in FiberSquareNaturality.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv
import HopfInvariantOne.Serre.FiberEquivalences as E
import HopfInvariantOne.Geometry.FiberSquareNaturality as F

module Construction {ℓ : Level} {A B C D : Pointed ℓ}
  (f : A →∙ B) (g : C →∙ D) (a : A ≃∙ C) (b : B ≃∙ D)
  (square : ≃∙map b ∘∙ f ≡ g ∘∙ ≃∙map a) where

  module Actual = F.Square f g (≃∙map a) (≃∙map b) square

  private
    composite : fiber∙ f ≃∙ fiber∙ g
    composite = compEquiv∙
      (compEquiv∙ (E.post-equivalence f b)
        (E.arrow-path-equivalence (≃∙map b ∘∙ f) (g ∘∙ ≃∙map a) square))
      (E.pre-equivalence g a)

  equivalence : fiber∙ f ≃∙ fiber∙ g
  equivalence .fst = Actual.on-fiber .fst , composite .fst .snd
  equivalence .snd = Actual.on-fiber .snd
