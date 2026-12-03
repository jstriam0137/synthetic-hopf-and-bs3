{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenGeometricPrimitiveRepresentative where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat.Order using (≤-trans)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteIntrinsicAdamsPage as Intrinsic
import HopfInvariantOne.Geometry.AdamsLayerLowerRestriction as Lower
import HopfInvariantOne.Geometry.SphereAugmentationPrimitive as Primitive
import HopfInvariantOne.Geometry.PrimitiveGeometricCycleRepresentative as Build
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Dual
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Delta
import HopfInvariantOne.Geometry.DegreeSixteenCofiberReadType as Read

private
  module T = Stages.Window 53 17 (36 , refl) using (Layer; Tower)
  module F = Sphere.Window.At 53 17 (36 , refl) 5 using (module I)
  module D = Intrinsic.Window 53 17 (36 , refl) using (module Single)
Continuation = T.Tower 5 F.I.S.next
module Actual (tail : Continuation) (v : Read.Reading) where
  private
    module A = T.Layer (tail .fst) using (obs; module S)
    module B = T.Layer (tail .snd .fst) using (obs; module S)
    module L = Primitive.At.Using F.I.S.projection 74 B.S.projection A.S.projection
      (λ d b → Lower.Window.At.kills 53 17 (36 , refl) (tail .fst) d (≤-trans b (1 , refl))) using (equivalence)
    module R = Build.At.From F.I.observations A.obs B.obs 71 (D.Single.complete (tail .fst) 72 16 (1 , refl) refl)
      (D.Single.complete (tail .snd .fst) 71 16 (1 , refl) refl) (L.equivalence .fst .fst (v .fst)) using (representative; is-cycle; reads)
  representative : πAb 72 (fiber∙ A.S.projection) .fst
  representative = R.representative
  is-cycle : isInKer (Dual.Duality.relative-first-differential B.S.projection A.S.projection 71) representative
  is-cycle = R.is-cycle
  reads : (x : coHomRed 75 ℤ/2 (PointedArrow.Cofiber A.S.projection)) → Dual.relative-evaluation 72 A.S.projection x .fst representative
    ≡ v .fst .fst .fst (Delta.Differential.differential A.S.projection F.I.S.projection ℤ/2 75 .fst x)
  reads = R.reads
