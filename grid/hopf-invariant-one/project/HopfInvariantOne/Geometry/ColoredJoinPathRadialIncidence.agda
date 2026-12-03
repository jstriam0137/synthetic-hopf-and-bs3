{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinPathRadialIncidence where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinPathRadialData as Data
import HopfInvariantOne.Geometry.ColoredJoinPathRadialComparison as Proof

module PathCell (B : Type₀) (b₀ : B) (m s t : ℕ) (v : L.Label m (suc s)) (i : F.Fin (suc (suc s))) where
  module On (f : L.At.A.Loops B b₀ s → EM ℤ/2 t) where
    open Data.PathCell.On B b₀ m s t v i f public using (deleted; source; result; middle)
    abstract
      actual : source ≡ result
      actual = Proof.At.start B b₀ m s t v i f ∙ Proof.At.end B b₀ m s t v i f
