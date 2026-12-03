{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableGeometricOperationDual where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations)
import HopfInvariantOne.Geometry.RelativeOperationDual as Dual
import HopfInvariantOne.Geometry.StableEMLayerSquareSpan as Span
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R

module At {X : Pointed₀} {L : EMCoordinates} (obs : Observations X L) (n m k : ℕ)
  (conn : isConnected (suc n) (typ X)) (bf : ∀ j → suc n ≤ EMCoordinates.degree L j)
  (bm : ∀ j → suc m ≤ EMCoordinates.degree L j) (simple : ∀ j → 2 ≤ EMCoordinates.degree L j)
  (minimum : ∀ j → suc k ≤ EMCoordinates.degree L j) where
  module S = Span.At obs n m k conn bf bm simple minimum using (generator; module In; module S)
  module In (i : ℕ) (stable : 3 + i < suc k + suc k) (inside : 3 + i ≤ n + m) where
    module D = Dual.At obs i using (Q; module G; module D; module C; π; equivalence)
    abstract
      complete : D.G.Complete
      complete x = PT.map (λ { (t , e) → t , S.S.E.generators-evaluation (R.CohomologySquares D.Q)
        D.C.generators S.generator (λ j → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl)) t ∙ e }) (S.In.covers (3 + i) stable inside x)
    equivalence : AbGroupEquiv D.π D.D.G
    equivalence = D.equivalence complete
