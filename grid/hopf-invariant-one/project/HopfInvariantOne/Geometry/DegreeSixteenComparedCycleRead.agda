{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenComparedCycleRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAbMap)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.DegreeSixteenCofiberReadType as Primitive
import HopfInvariantOne.Geometry.DegreeSixteenGeometricPrimitiveRepresentative as Rep
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17TopCoordinate as Top
import HopfInvariantOne.Geometry.RelativeCofiberSquareEvaluation as Pairing
import HopfInvariantOne.Geometry.FixedStageCofiberBoundary as Boundary
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Dual
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits

private
  module T = Stages.Window 53 17 (36 , refl) using (Layer)
  module H = Sphere.Window.At 53 17 (36 , refl) 5 using (module I)
module Actual (tail : Rep.Continuation) (r : Five.At.Stage.R.RealizationData 59) where
  private
    module F = T.Layer (tail .fst) using (module S)
    module G = Five.At.Stage.R.Chosen 59 r using (module S; layer-generator; differential-on-generator)
  module At (a : F.S.next →∙ G.S.next) (over : G.S.projection ∘∙ a ≡ idfun∙ H.I.S.next ∘∙ F.S.projection) (v : Primitive.Reading) where
    private
      module R = Rep.Actual tail v using (representative)
      module P = Pairing.At F.S.projection G.S.projection a (idfun∙ H.I.S.next) (sym over) using (module S; module In)
      module B = Boundary.At F.S.projection G.S.projection H.I.S.projection a (sym over) using (point)
      z = G.layer-generator Top.top
    image = πAbMap 72 P.S.T.on-fiber .fst R.representative
    -- Evaluates the image of the genuine cycle on the named Sq¹⁶ generator.
    value : Dual.relative-evaluation 72 G.S.projection z .fst image ≡ invEq (Bits.binary .fst) true
    value = sym (P.In.pairing 72 R.representative z) ∙ Rep.Actual.reads tail v (coHomFun∙ 75 P.S.C.map z)
      ∙ cong (v .fst .fst .fst) (B.point 75 z ∙ G.differential-on-generator Top.top) ∙ v .snd
