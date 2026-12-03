{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalDiagonalWindow where

open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Continuation.CanonicalDiagonalCriterion as Window
import HopfInvariantOne.Continuation.CanonicalDiagonalFaces as Faces

module At (b c w : ℕ) (fits : w ≤ b) (fits′ : w ≤ c)
  (s : Canonical.Factor.Continuation b w fits) (t : Canonical.Factor.Continuation c w fits′) where
  private module W = Window.At b c w fits fits′ s t using (module From)
  private module F = Faces.At b c w fits fits′ s t using (faces)
  open W.From F.faces public using (ghosts; augmentation; higher)
