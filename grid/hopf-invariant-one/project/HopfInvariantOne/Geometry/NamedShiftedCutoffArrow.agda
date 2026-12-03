{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NamedShiftedCutoffArrow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (_∸_; znots)
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRealized as Eight
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Rows
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as End
import HopfInvariantOne.Geometry.SphereFiniteBaseWindow as Fin
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Comparison.Homology as H

module At (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.E.Realization r) where
  private
    module A = Five.At.Stage.R.Chosen 59 r using (module S)
    module B = EM.Stage {X = A.S.next} {L = Rows.coordinates} (s .fst) using (next; projection)
  One = EM.Observations B.next End.coordinates
  module With (one : One) where
    private
      module C = EM.Stage {X = B.next} {L = End.coordinates} one using (next; projection)
      module F = Fin.AfterFirst 58 70 (λ p → znots (cong (_∸ 60) p)) A.S.projection B.projection C.projection (idfun∙ C.next) using (tower)
    module Q = Shift.Window F.tower 70 using (geometric-d₂; source; target)
    module SH = H.Construction Q.source using (Homology)
    module TH = H.Construction Q.target using (Homology)
