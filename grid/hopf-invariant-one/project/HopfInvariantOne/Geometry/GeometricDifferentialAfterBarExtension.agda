{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricDifferentialAfterBarExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as A
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as E
import HopfInvariantOne.Geometry.FreeBarPrefixEvaluation as O
import HopfInvariantOne.Geometry.FreeBarWordExtensionLinearity as L
import HopfInvariantOne.Geometry.CohomologyLayerComplex as D
import HopfInvariantOne.Geometry.BoundedOperationBoundary as N

-- Upper composite in the forward chain square, on an arbitrary bar class.
module At (range : G.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (more : w ≤ suc k)
  {X₀ X₁ X₂ : Pointed₀} (f : X₂ →∙ X₁) (g : X₁ →∙ X₀) where
  private
    X = PointedArrow.Cofiber f
    Y = PointedArrow.Cofiber g
  module From (high : E.At.Values range (suc s) k w ample X)
    (low : E.At.Values range s (suc k) w more Y)
    (a : ℕ) (θ : BasisWord (suc a)) (t : ℕ) (ok : suc a + t ≤ w) where
    private
      r = suc a + t
      module Ox = O.At.In.InDegree range (suc s) k w ample X high a θ t ok using (tail-fits; operate)
      module Oy = O.At.In.InDegree range s (suc k) w more Y low a θ t ok using (operate)
      src = Bar.In.free-leading range t (suc s)
      dst = E.At.H range s (suc k) w more Y r
      d : (j : ℕ) → AbGroupHom (E.At.H range (suc s) k w ample X j) (E.At.H range s (suc k) w more Y j)
      d j = D.Differential.differential f g ℤ/2 (suc (k + j))
      op = A.At.action range a θ t (suc s)
      ht = E.At.In.extension range (suc s) k w ample X high t Ox.tail-fits
      hr = E.At.In.extension range (suc s) k w ample X high r ok
      lhs mid rhs : src .fst → dst .fst
      lhs x = d r .fst (hr .fst (op .fst x))
      mid x = d r .fst (Ox.operate .fst (ht .fst x))
      rhs x = Oy.operate .fst (d t .fst (ht .fst x))
      evaluates : (x : src .fst) → lhs x ≡ mid x
      evaluates x = cong (d r .fst) (L.At.By.linear range (suc s) k w ample X high a θ t ok x)
      crosses : (x : src .fst) → mid x ≡ rhs x
      crosses x = N.At.From.Coefficient.boundary range (suc s) s k w ample more f g high low a θ t ok (ht .fst x)
    abstract
      equivariant : (x : src .fst) → lhs x ≡ rhs x
      equivariant x = evaluates x ∙ crosses x
