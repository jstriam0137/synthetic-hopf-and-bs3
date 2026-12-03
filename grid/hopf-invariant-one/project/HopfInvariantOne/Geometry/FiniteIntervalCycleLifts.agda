{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteIntervalCycleLifts where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Homotopy.Group.Base using (πIso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as LES
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Serre.IntervalFiberTriangle as Triangle
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality as Nat

-- Kernel at the first page. Only the *short* upper fiber needs
-- homogeneity to compare the two pointed boundary maps. For finite
-- EM stages this always follows from the actual fiber sequence.
module At {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) (hom : isHomogeneous (fiber∙ f)) (n : ℕ) where
  private
    module T = Triangle.Construction f g using (Last; F; Whole; restrict; e; equivalence; boundary-square)
    module L = LES.Sequence T.restrict n using (boundary; kernel-boundary)
    e = πIso T.equivalence (suc n)
  δ = D.Duality.relative-first-differential f g n
  res = πAbMap (suc n) T.restrict
  abstract
    lifts : (x : πAb (suc n) T.Last .fst) → isInKer δ x → isInIm res x
    lifts x killed = L.kernel-boundary x (sym (retEq (e .fst) (L.boundary .fst x))
      ∙ cong (invEq (e .fst)) (sym (map-compose n T.e (boundary T.restrict) z)
        ∙ cong (λ m → πAbMap n m .fst z) (T.boundary-square hom)
        ∙ killed ∙ sym (IsGroupHom.pres1 (e .snd))) ∙ retEq (e .fst) _)
      where
      z : πAb n (Ω T.Last) .fst
      z = invEq (homotopy-loop-shift-one n T.Last .fst) x
module Finite {X : Pointed₀} {L K : EM.EMCoordinates}
  (obs : EM.Observations X L) (next : EM.Observations (EM.Stage.next {X = X} {L = L} obs) K) (n : ℕ) where
  private
    module A = EM.Stage {X = X} {L = L} obs using (next; projection)
    module B = EM.Stage {X = A.next} {L = K} next using (next; projection)
  open At {A = B.next} {B = A.next} {C = X} B.projection A.projection (Nat.stage-homogeneous {X = A.next} {L = K} next) n public using (lifts)
