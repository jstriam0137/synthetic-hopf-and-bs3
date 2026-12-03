{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17GeometricTargetComparison where

-- An actual secondary target of the sphere tower with the degree-74
-- third observation injects into the normalized (3,17) cobar group.
-- Every nonzero geometric target goes to h₀h₃².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (_∸_; znots)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (module FiberLES)
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Rep
import HopfInvariantOne.Geometry.DetectedObservationPreventsLift as Detect
import HopfInvariantOne.Geometry.SphereFiniteBaseWindow as Finite
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as Read
import HopfInvariantOne.Geometry.Degree17ThirdIncoming as Incoming
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Col
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Geometry.Degree17TerminalTargetMap as Base
import HopfInvariantOne.Geometry.DetectedObservationBoundary as Hit
import HopfInvariantOne.Algebra.TerminalWindowComparison as Join
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Algebra.WangBigradedOperations as Ops

module At (r : Five.At.Stage.R.RealizationData 59) where
  private module G = Five.At.Stage.R.Chosen 59 r using (module S)
  module Second {L : EM.EMCoordinates} (obs : EM.Observations G.S.next L) where
    private module I = Incoming.At {X = G.S.next} {L = L} obs using (module S; module C; module P; module On)
    module On (g : Col.E.Generators (CohomologySquares I.C.Cofiber)) where
      private module V = I.On g using (third; module Terminal)
      module Terminal (one : EM.Observations I.S.next Read.coordinates)
        (eq : (j : Fin 1) → I.P.connecting .fst ST.∣ one j ∣₂ ≡ V.third) where
        private
          module Z = V.Terminal one eq using (zero)
          module T = EM.Stage {X = I.S.next} {L = Read.coordinates} one using (next; projection)
          module R = Read.At {X = I.S.next} one using (read; faithful)
          SphereMaps = S₊∙ 74 →∙ I.S.next
          detects : SphereMaps → Type₀
          detects z = ¬ (coHomFun∙ {G = ℤ/2} 74 z ST.∣ one fzero ∣₂ ≡ 0ₕ∙ 74 {G = ℤ/2} {A = S₊∙ 74})
        module Tail {U : Pointed₀} (c : U →∙ T.next) where
          private
            module F = Finite.AfterFirst 58 70 (λ p → znots (cong (_∸ 60) p)) {X₂ = G.S.next} {X₃ = I.S.next} {X₄ = T.next} {X₅ = U} G.S.projection I.S.projection T.projection c using (module Page)
            module M = Join.At.With F.Page.window R.read R.faithful Z.zero using (coordinate; target-map; on-cycle; reflects; to-named; on-one; module On)
            module N = M.On SphereMaps (Rep.At.cl 72 {X = I.S.next}) detects (Hit.At.nonzero {X = I.S.next} one)
              using (layer-class; detected-nonzero; detected-to-named)
          module Differential = F.Page.Differential using (module TH; module SH; layer-cycle; d2Hom)
          open M public using (coordinate; target-map; on-cycle; reflects; to-named; on-one)
          open N public
