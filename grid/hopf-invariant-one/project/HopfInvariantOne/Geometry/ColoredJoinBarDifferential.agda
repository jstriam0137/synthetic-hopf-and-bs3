{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinBarDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun)
import HopfInvariantOne.Geometry.ColoredJoinLayerDifferential as Geo
import HopfInvariantOne.Geometry.ColoredJoinRadialLoopLayer as Layer
import HopfInvariantOne.Geometry.ColoredJoinRadialDifferential as Cell
import HopfInvariantOne.Geometry.ColoredJoinFiniteFaceMatrix as Sum
import HopfInvariantOne.Geometry.ColoredJoinParameterFaces as F

module At (B : Type₀) (b₀ : B) (m s t : ℕ) where
  module S = Layer.At B b₀ m s t using (coordinates; Y)
  module U = Layer.At B b₀ m (suc s) t using (coordinates; A; module J)
  module G = Geo.At B b₀ m s (s + t) ℤ/2 using (differential)
  formula : (x : S.Y .fst) → U.coordinates .fst .fst (G.differential .fst x) ≡ λ v →
    Sum.Sum.total U.A (suc (suc s))
      (λ i → coHomFun t (U.J.P.A.face (F.position i)) (S.coordinates .fst .fst x (F.selected v i .fst)))
  formula x = funExt λ v → Cell.At.differential B b₀ m s t v x
