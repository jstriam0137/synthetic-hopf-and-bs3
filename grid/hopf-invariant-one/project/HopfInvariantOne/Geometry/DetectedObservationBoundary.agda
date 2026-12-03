{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DetectedObservationBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as Read
import HopfInvariantOne.Geometry.DetectedObservationPreventsLift as Detect
import HopfInvariantOne.Geometry.HomotopyBoundaryDetection as B
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Rep
open import HopfInvariantOne.Geometry.HomotopyLES using (module FiberLES; πAb)

module At {X : Pointed₀} (one : EM.Observations X Read.coordinates) where
  private
    module S = EM.Stage {X = X} {L = Read.coordinates} one using (next; projection)
    module P = FiberLES S.projection using (F; boundary; kernel-boundary)
    module H = AbGroupStr (πAb 71 P.F .snd)
  abstract
    nonzero : (z : S₊∙ 74 →∙ X) → ¬ (coHomFun∙ {G = ℤ/2} 74 z ST.∣ one fzero ∣₂ ≡ 0ₕ∙ 74 {G = ℤ/2} {A = S₊∙ 74})
      → ¬ (P.boundary 71 .fst (Rep.At.cl 72 {X = X} z) ≡ H.0g)
    nonzero z nz = B.At.nonzero {A = S.next} {B = X} S.projection 71 (Rep.At.cl 72 {X = X} z) (Detect.At.no-lift {X = X} one z nz)
