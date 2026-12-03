{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinLayerDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomHom∙)
open import HopfInvariantOne.Geometry.ColoredJoinTotalBoundary using (adjoin-map)
import HopfInvariantOne.Geometry.ColoredJoinTotalLayers as Layer
import HopfInvariantOne.Geometry.CofiberCounit as Cone
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

-- The coboundary exists also when the source or target has no colors.
module At (B : Type₀) (b₀ : B) (m s d : ℕ) (G : AbGroup ℓ-zero) where
  module S = Layer.At B b₀ m s using (advance; Layer)
  module U = Layer.At B b₀ m (suc s) using (advance; Layer)
  module C = Cone.PointedArrow (adjoin-map S.advance) using (quotient)
  module L = LES.Sequence (adjoin-map U.advance) G d using (connecting)
  differential : AbGroupHom (coHomRedGr d G S.Layer) (coHomRedGr (suc d) G U.Layer)
  differential = compGroupHom (coHomHom∙ d C.quotient) L.connecting
