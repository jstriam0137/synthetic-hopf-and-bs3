{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalToCutoffSourceDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isContr→isProp)
open import Cubical.Data.Nat using (_∸_; znots)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Geometry.ShiftedTowerNaturality as Natural
import HopfInvariantOne.Geometry.CutoffSeventeenTowerMap as Compare
import HopfInvariantOne.Geometry.DegreeSixteenCofiberReadType as Primitive
import HopfInvariantOne.Geometry.DegreeSixteenGeometricPrimitiveRepresentative as Rep
import HopfInvariantOne.Geometry.DegreeSixteenComparedCycleRead as Read
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRealized as Eight
import HopfInvariantOne.Geometry.Degree17TopCoordinate as Top
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Rows
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as End
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.SphereFiniteBaseWindow as Fin
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Dual
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Algebra.DetectedImageCycle as Detect

module At (tail : Compare.Continuation) (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.E.Realization r) where
  private
    module A = Five.At.Stage.R.Chosen 59 r using (module S; layer-generator)
    module B = EM.Stage {X = A.S.next} {L = Rows.coordinates} (s .fst) using (next; projection)
  module With (one : EM.Observations B.next End.coordinates) (v : Primitive.Reading) where
    private
      module C = EM.Stage {X = B.next} {L = End.coordinates} one using (next; projection)
      module F = Fin.AfterFirst 58 71 (λ p → znots (cong (_∸ 60) p)) A.S.projection B.projection C.projection (idfun∙ C.next) using (initial-relative-contractible)
      module R = Rep.Actual tail v using (representative; is-cycle)
    module T = Compare.From.With tail r s one using (Chosen; realize; homogeneous)
    module Chosen (m : T.Chosen) where
      private
        module I = Natural.Naturality (T.realize m) T.homogeneous 70 using (source-map; sourceHomologyMap)
        module F₀ = Natural.Naturality.F (T.realize m) T.homogeneous 70 using (source)
        module F₁ = Natural.Naturality.G (T.realize m) T.homogeneous 70 using (source)
        module S = H.Construction F₀.source using (Cycles; Homology; class)
        module Q = H.Construction F₁.source using (module Hg)
        module D = Detect.At F₀.source F₁.source I.source-map (isContr→isProp F.initial-relative-contractible) using (detect)
        module V = Read.Actual.At tail r (m .fst .fst) (m .fst .snd) v using (value)
        cycle : S.Cycles .fst
        cycle = R.representative , R.is-cycle
      z : S.Homology .fst
      z = S.class cycle
      nonzero : I.sourceHomologyMap .fst z ≡ Q.Hg.0g → ⊥
      nonzero = D.detect (Dual.relative-evaluation 72 A.S.projection (A.layer-generator Top.top)) cycle V.value
