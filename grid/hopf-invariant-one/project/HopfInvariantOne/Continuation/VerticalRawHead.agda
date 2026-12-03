{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.VerticalRawHead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Pushout.Base using (inl)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircaseLayers as Layers
import HopfInvariantOne.Continuation.StaircaseSplitHeadSource as Head

module At {ℓ : Level} (grid : Stair.Grid ℓ) (n i j : ℕ) where
  private module L = Layers.Construction grid using (module V; equivalence; WedgeLayers)
  private module H = Head.At grid n i j using (enter)
  private
    back = ≃∙map (invEquiv∙ (L.equivalence (suc n) i j))
  abstract
    enters : (x : typ (L.V.Cell i (suc (n + j)))) → back .fst (inl x) ≡ H.enter x
    enters x = refl
