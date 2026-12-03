{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CutoffSeventeenShiftedWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (_∸_; znots)
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRealized as Eight
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Rows
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as End
import HopfInvariantOne.Geometry.Degree17TopCoordinate as Top
import HopfInvariantOne.Geometry.DegreeSeventeenEightBoundaryCoordinate as Middle
import HopfInvariantOne.Geometry.BinaryLayerBoundaryAgreement as Boundary
import HopfInvariantOne.Geometry.SphereFiniteBaseWindow as Finite
import HopfInvariantOne.Geometry.PinnedShiftedTowerComparison as Change

module At (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.E.Realization r) where
  private
    module U = Five.At.Stage.R.Chosen 59 r using (module S)
    module V = EM.Stage {X = U.S.next} {L = Rows.coordinates} (s .fst) using (next; projection)
    module A = Top.At r using (read; faithful)
    module B = Middle.At {X = U.S.next} (s .fst) using (read; faithful)
  module With (obs : EM.Observations V.next End.coordinates) where
    private
      module Z = EM.Stage {X = V.next} {L = End.coordinates} obs using (next; projection)
      module C = End.At obs using (read; faithful)
      end = idfun∙ Z.next
      module F = Finite.AfterFirst 58 70 (λ p → znots (cong (_∸ 60) p)) U.S.projection V.projection Z.projection end using (tower)
    tower = F.tower
    module W = Change.Window tower 70 using (module P; module S; module From)
    module Homology = W.From (Boundary.At.Read.point U.S.projection 72 A.read A.faithful)
      (Boundary.At.Read.point V.projection 71 B.read B.faithful) (Boundary.At.Read.point Z.projection 71 C.read C.faithful)
      (Boundary.Identity.point Z.next 70) using (source; target; module D)
