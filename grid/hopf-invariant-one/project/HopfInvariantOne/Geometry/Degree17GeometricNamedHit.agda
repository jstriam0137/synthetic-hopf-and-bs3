{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17GeometricNamedHit where

-- A geometric hit on a detected terminal layer exhibits a source with
-- value h₄ and image with value h₀h₃², on the same 60-sphere window.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (_∸_; znots)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.ThreeStageSphereProjection as Proj
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Rep
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as Read
import HopfInvariantOne.Geometry.Degree17ThirdIncoming as Incoming
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Col
import HopfInvariantOne.Geometry.SphereFiniteBaseWindow as Finite
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
import HopfInvariantOne.Geometry.Degree17GeometricTargetComparison as Target
import HopfInvariantOne.Geometry.Degree17GeometricFirstLineComparison as Source
import HopfInvariantOne.Algebra.Cutoff17GeometricDifferential as Transport
import HopfInvariantOne.Algebra.NamedDifferentialHit as Named
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as H
import HopfInvariantOne.Algebra.WangBigradedOperations as Ops

module At (r : Five.At.Stage.R.RealizationData 59) where
  private module G = Five.At.Stage.R.Chosen 59 r using (module S)
  module Second {L : EM.EMCoordinates} (obs : EM.Observations G.S.next L) where
    private module I = Incoming.At {X = G.S.next} {L = L} obs using (module S; module C; module P; module On)
    module On (g : Col.E.Generators (CohomologySquares I.C.Cofiber)) where
      private module V = I.On g using (third)
      module Terminal (one : EM.Observations I.S.next Read.coordinates)
        (eq : (j : Fin 1) → I.P.connecting .fst ST.∣ one j ∣₂ ≡ V.third) where
        private module E = EM.Stage {X = I.S.next} {L = Read.coordinates} one using (next; projection)
        module Tail {U : Pointed₀} (c : U →∙ E.next) where
          private
            module F = Finite.AfterFirst 58 70 (λ p → znots (cong (_∸ 60) p)) {X₂ = G.S.next} {X₃ = I.S.next} {X₄ = E.next} {X₅ = U} G.S.projection I.S.projection E.projection c using (module Page; finite-base-d2-image)
            module A = Sphere.Initial 59 using (module S)
            module Z = AbGroupStr (πAb 72 (S₊∙ 60) .snd)
          module S = Source.At.Tail r {V = I.S.next} {W = E.next} {U = U} I.S.projection E.projection c using (source-map; to-h₄; reflects)
          module T = Target.At.Second.On.Terminal.Tail r {L = L} obs g one eq c using (module Differential; target-map; layer-class; detected-nonzero; detected-to-named; to-named; reflects)

          private
            module D = T.Differential
            module N = Named.At {S = D.SH.Homology} {T = D.TH.Homology}
              {A = Ops.At.Source 0} {B = Ops.At.Target 0} D.d2Hom S.source-map T.target-map
              (H.class 4) (Ops.At.expected 0) S.to-h₄ T.to-named using (Witness; identify)
          open N public using (Witness; identify)
          abstract
            observed-hit : (z : S₊∙ 74 →∙ I.S.next) → ¬ (coHomFun∙ {G = ℤ/2} 74 z ST.∣ one fzero ∣₂ ≡ 0ₕ∙ 74 {G = ℤ/2} {A = S₊∙ 74})
              → PT.∥ Σ[ x ∈ D.SH.Homology .fst ] (D.d2Hom .fst x ≡ T.layer-class z) ∥₁ → PT.∥ Witness ∥₁
            observed-hit z detected = identify (T.layer-class z) (T.detected-nonzero z detected)

            from-sphere : (z : S₊∙ 74 →∙ I.S.next)
              → ¬ (coHomFun∙ {G = ℤ/2} 74 z ST.∣ one fzero ∣₂ ≡ 0ₕ∙ 74 {G = ℤ/2} {A = S₊∙ 74})
              → Rep.At.cl 72 (((A.S.projection ∘∙ G.S.projection) ∘∙ I.S.projection) ∘∙ z) ≡ Z.0g
              → PT.∥ Witness ∥₁
            from-sphere z detected zero = observed-hit z detected
              (F.finite-base-d2-image (Rep.At.cl 72 z) (Proj.forward-read 72 A.S.projection G.S.projection I.S.projection z ∙ zero))

          module Detected (hit : PT.∥ Witness ∥₁) where
            private module Transfer = Transport.At.With {S = D.SH.Homology} {T = D.TH.Homology} D.d2Hom S.source-map T.target-map S.reflects T.reflects hit
            open Transfer public using (source; target; differential; commutes; base)
            abstract
              on-source : (x : D.SH.Homology .fst) → S.source-map .fst x ≡ H.class 4
                → T.target-map .fst (D.d2Hom .fst x) ≡ Ops.At.expected 0
              on-source x reads = sym (commutes x) ∙ cong (differential .fst) reads ∙ base
