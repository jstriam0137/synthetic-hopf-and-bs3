{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17EightNamedHit where

-- Both ends belong to the specified eight-observation geometric window.
-- The application uses its already constructed geometric h₄ cycle.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRealized as Eight
import HopfInvariantOne.Geometry.Degree17EightFirstLine as H
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Col
import HopfInvariantOne.Geometry.Degree17ThirdIncoming as Incoming
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as Read
import HopfInvariantOne.Geometry.Degree17EightTargetComparison as Coord
import HopfInvariantOne.Geometry.Degree17GeometricNamedHit as Hit
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Algebra.WangBigradedOperations as O

module At (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.E.Realization r) where
  private
    module G = Five.At.Stage.R.Chosen 59 r using (module S)
    module I = Incoming.At {X = G.S.next} {L = Col.coordinates} (s .fst) using (module S; module P; module On)
    g = Coord.Coordinates.generators {X = G.S.next} (s .fst)
    module V = I.On g using (third)
  module Terminal (one : EM.Observations I.S.next Read.coordinates)
    (equation : (j : Fin 1) → I.P.connecting .fst ST.∣ one j ∣₂ ≡ V.third) where
    private module E = EM.Stage {X = I.S.next} {L = Read.coordinates} one using (next; projection)
    module Tail {U : Pointed₀} (c : U →∙ E.next) where
      private
        module W = Hit.At.Second.On.Terminal.Tail r {L = Col.coordinates} (s .fst) g one equation {U = U} c
          using (Witness; from-sphere; module Detected)
      open W public using (Witness; from-sphere)
      module Detected (hit : PT.∥ Witness ∥₁) where
        private
          module N = W.Detected hit using (source; target; differential; base; on-source)
          module A = H.At.Tail r s {W = E.next} {U = U} E.projection c using (h₄; cobar-value)
        open N public using (source; target; differential; base)
        geometric-h₄-value = N.on-source A.h₄ A.cobar-value
