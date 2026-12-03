{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17TerminalTargetMap where

-- An actual secondary target of the sphere tower with the degree-74
-- third observation injects into the normalized (3,17) cobar group.
-- Every nonzero geometric target goes to h₀h₃².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (_∸_; znots)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SphereFiniteBaseWindow as Finite
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as Read
import HopfInvariantOne.Geometry.Degree17ThirdIncoming as Incoming
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Col
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
import HopfInvariantOne.Algebra.Cutoff17DetectedTarget as Compare

module At (r : Five.At.Stage.R.RealizationData 59) where
  private module G = Five.At.Stage.R.Chosen 59 r using (module S)
  module Second {L : EM.EMCoordinates} (obs : EM.Observations G.S.next L) where
    private module I = Incoming.At {X = G.S.next} {L = L} obs using (module S; module C; module P; module On)
    module On (g : Col.E.Generators (CohomologySquares I.C.Cofiber)) where
      private module V = I.On g using (third; module Terminal)
      module Terminal (one : EM.Observations I.S.next Read.coordinates)
        (eq : (j : Fin 1) → I.P.connecting .fst ST.∣ one j ∣₂ ≡ V.third) where
        private
          module T = EM.Stage {X = I.S.next} {L = Read.coordinates} one using (next; projection)
          module R = Read.At {X = I.S.next} one using (read; faithful)
          module Z = V.Terminal one eq using (zero)
        module Tail {U : Pointed₀} (c : U →∙ T.next) where
          private
            module F = Finite.AfterFirst 58 70 (λ p → znots (cong (_∸ 60) p)) {X₂ = G.S.next} {X₃ = I.S.next} {X₄ = T.next} {X₅ = U} G.S.projection I.S.projection T.projection c using (module Page)
            module M = Compare.At F.Page.target R.read R.faithful Z.zero
          open M public using (coordinate; target-map; on-cycle; reflects; to-named; on-one; class-nonzero)
