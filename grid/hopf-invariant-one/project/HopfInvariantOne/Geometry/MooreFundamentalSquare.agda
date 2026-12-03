{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.MooreFundamentalSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ; isProp→isSet)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (≤-refl; zero-≤; suc-≤-suc)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
import HopfInvariantOne.Geometry.AttachingConeBottomWitness as Witness
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SphericalInitialLifts as Spherical
import HopfInvariantOne.Geometry.DegreeTwoSquareDetection as Two
import HopfInvariantOne.Geometry.BoundedSquareDetectionTransport as Bounded
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq

module At (k : ℕ) where
  private
    module I = Spherical.Initial k using (N; X; twice)
    module C = Cof.PointedArrow I.twice using (Cofiber; quotient)
    module D = Detect.At k (suc k) 1 ≤-refl (suc-≤-suc zero-≤) I.twice using (detects)

  -- The stated output degree uses n+1, as do the positive square operations.
  detects : (y : coHomRed I.N ℤ/2 C.Cofiber)
    → ¬ (coHomFun∙ I.N C.quotient y ≡ 0ₕ∙ I.N)
    → ¬ (Sq.SqRed⁺ {A = C.Cofiber} I.N 1 y ≡ 0ₕ∙ _)
  detects y nonzero = PT.rec (isPropΠ λ _ → isProp⊥)
    (λ w → D.detects w y nonzero)
    (Two.first-stage-degree-two k)
