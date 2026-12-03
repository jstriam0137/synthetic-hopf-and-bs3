{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.DetectedSquareOnBottom where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ; isProp→isSet)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberBottomGenerator as Bottom
import HopfInvariantOne.Geometry.AttachingConeBottomWitness as Witness
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.BoundedSquareDetectionTransport as Bounded
import HopfInvariantOne.Geometry.SuspendedSqWitness as Detect
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq

module At (k a i : ℕ) (above : 2 + k ≤ suc a) (bound : i ≤ 2 + k)
  (f : S₊∙ (suc a) →∙ S₊∙ (2 + k)) where
  private
    N = 2 + k
    module C = Cof.PointedArrow f using (Cofiber; quotient)
    module B = Bottom.Sphere k using (module P; nonnull-is-generator)
    module W = Witness.At k a (N + i) above f (Sq.Sq⁺∙ N i) using (detects-extension)
    module D = Bounded.At C.Cofiber N i bound using (detects)

    classifies : (x : coHomRed N ℤ/2 (S₊∙ N)) → ¬ (x ≡ 0ₕ∙ N) → x ≡ ST.∣ B.P.I.fundamental ∣₂
    classifies = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
      λ v nz → cong ST.∣_∣₂ (B.nonnull-is-generator v λ p → nz (cong ST.∣_∣₂ p))
  detects : Detect.Witness C.Cofiber N i bound → (y : coHomRed N ℤ/2 C.Cofiber)
    → ¬ (coHomFun∙ N C.quotient y ≡ 0ₕ∙ N) → ¬ (Sq.SqRed⁺ {A = C.Cofiber} N i y ≡ 0ₕ∙ (N + i))
  detects w y nz = W.detects-extension (w .fst) y (D.detects w) (classifies _ nz)
