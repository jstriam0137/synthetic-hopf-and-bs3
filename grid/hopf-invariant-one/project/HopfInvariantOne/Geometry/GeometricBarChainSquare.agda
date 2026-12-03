{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricBarChainSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as B
import HopfInvariantOne.Geometry.CohomologyLayerComplex as D
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as E
import HopfInvariantOne.Geometry.FreeBarPrefixEvaluation as Op
import HopfInvariantOne.Geometry.FreeBarOperationGeneratorTest as Test
import HopfInvariantOne.Geometry.GeometricDifferentialAfterBarExtension as Upper
import HopfInvariantOne.Geometry.BarExtensionAfterDifferential as Lower

module At (range : G.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (more : w ≤ suc k)
  {X₀ X₁ X₂ : Pointed₀} (f : X₂ →∙ X₁) (g : X₁ →∙ X₀) where
  private
    X = PointedArrow.Cofiber f
    Y = PointedArrow.Cofiber g
    H : ℕ → AbGroup ℓ-zero
    H = E.At.H range s (suc k) w more Y
    src : ℕ → AbGroup ℓ-zero
    src t = B.In.free-leading range t (suc s)
  module From (next : E.At.Values range (suc s) k w ample X) (previous : E.At.Values range s (suc k) w more Y) where
    private
      high = E.At.In.extension range (suc s) k w ample X next
      low = E.At.In.extension range s (suc k) w more Y previous
      differential : (t : ℕ) → AbGroupHom (E.At.H range (suc s) k w ample X t) (H t)
      differential t = D.Differential.differential f g ℤ/2 (suc (k + t))
      lhs rhs : (t : ℕ) → t ≤ w → AbGroupHom (src t) (H t)
      lhs t b = compGroupHom (high t b) (differential t)
      rhs t b = compGroupHom (B.In.differential range t s) (low t b)
      act : (a : ℕ) (θ : BasisWord (suc a)) (t : ℕ) → suc a + t ≤ w → H t .fst → H (suc a + t) .fst
      act a θ t b = Op.At.In.InDegree.operate range s (suc k) w more Y previous a θ t b .fst
    OnGenerators = Test.At.From.Units range (suc s) w H lhs rhs
    complete : OnGenerators → (t : ℕ) (b : t ≤ w) (z : src t .fst) → lhs t b .fst z ≡ rhs t b .fst z
    complete units = Test.At.From.To.complete range (suc s) w H lhs rhs act units
      (Upper.At.From.equivariant range s k w ample more f g next previous)
      (Lower.At.equivariant range s (suc k) w more Y previous)
