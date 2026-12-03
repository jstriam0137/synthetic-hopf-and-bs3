{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinPathRadialComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinPathRadialData as Data
import HopfInvariantOne.Geometry.ColoredJoinRadialIncidence as Local
import HopfInvariantOne.Geometry.ColoredJoinPathIncidence as Paths

module At (B : Type₀) (b₀ : B) (m s t : ℕ) (v : L.Label m (suc s)) (i : F.Fin (suc (suc s)))
  (f : L.At.A.Loops B b₀ s → EM ℤ/2 t) where
  open Data.PathCell.On B b₀ m s t v i f using (deleted; ψ; source; middle; result)
  abstract
    start : source ≡ middle
    start = Paths.At.Coefficient.geometric B b₀ m s (s + t) v i ℤ/2 ψ
    end : middle ≡ result
    end = Local.At.radial (L.At.Total B b₀ v) s t deleted i
