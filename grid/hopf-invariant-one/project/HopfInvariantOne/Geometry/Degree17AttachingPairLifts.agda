{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17AttachingPairLifts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _∸_; znots)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Nat.Order using (_≤_; <→≢)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.SphericalInitialLifts as Initial
import HopfInvariantOne.Geometry.SphereFiveCoordinateDetection as Bottom
import HopfInvariantOne.Geometry.BoundedSquareDetectionTransport as Op
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.FiniteEMLifting as L
import HopfInvariantOne.Geometry.FiniteEMPointedSphereLifts as Lift
import HopfInvariantOne.Geometry.Degree17HopfSquareReadout as Read
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.HSpaceFirstLineWitness as W
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real

private
  off : (j : Fin 5) → ¬ (Col.degree j ≡ 74)
  off (0 , q) p = znots (cong (_∸ 60) p)
  off (1 , q) p = znots (cong (_∸ 61) p)
  off (2 , q) p = znots (cong (_∸ 63) p)
  off (3 , q) p = znots (cong (_∸ 67) p)
  off (4 , q) p = znots (cong (_∸ 74) (sym p))
  off (suc (suc (suc (suc (suc n)))) , ()) p

module At (first : S₊∙ 67 →∙ S₊∙ 60) (second : S₊∙ 74 →∙ S₊∙ 67)
  (p : 8 ≤ 60) (q : 8 ≤ 67) (wf : Witness (cofib∙ (first .fst)) 60 8 p) (ws : Witness (cofib∙ (second .fst)) 67 8 q)
  (r : Five.At.Stage.R.RealizationData 59) where
  private
    module First′ = Initial.Initial.Other 58 66 (<→≢ (6 , refl)) first using (module C; lift)
    module D = Op.At (cofib∙ (first .fst)) 60 8 p using (detects)
    module G = Five.At.Stage.R.Chosen 59 r using (module S; layer-generator; generator-restriction)
    module P = LES.Sequence G.S.projection ℤ/2 74 using (connecting)
    module Q = Cof.PointedArrow G.S.projection using (Cofiber)
    eight : Fin 5
    eight = fsuc (fsuc (fsuc fzero))
  Lower = First′.C.LiftData
  lower-exists : PT.∥ Lower ∥₁
  lower-exists = First′.lift
  abstract
    read-lower : (v : Lower) → ¬ (coHomFun∙ 67 (v .fst) ST.∣ r .fst eight ∣₂ ≡ 0ₕ∙ 67)
    read-lower (v , eq) = Bottom.At.coordinate-detects 58 eight 66 (7 , refl) first r v eq (wf .fst) (D.detects wf)
  module On (v : Lower) where
    private module C = L.Coordinates (r .fst) (v .fst ∘∙ second) using (LiftData)
    Factor = C.LiftData
    exists : PT.∥ Factor ∥₁
    exists = Lift.At.off {L′ = Five.At.L 59} (r .fst) 72 (v .fst ∘∙ second) off
    module Evaluation (z : Factor) where
      private
        module R = Read.At second q ws G.S.projection (z .fst) (v .fst) (λ a i → z .snd (~ i) .fst a)
        j : Fin 5
        j = fsuc (fsuc (fsuc fzero))
      abstract
        detects : (q : coHomRed 74 ℤ/2 G.S.next)
          → P.connecting .fst q ≡ Col.E.evaluate (Real.CohomologySquares Q.Cofiber) G.layer-generator Col.relation16
          → ¬ (coHomFun∙ 74 (z .fst) q ≡ 0ₕ∙ 74)
        detects q eq = R.detects G.layer-generator q eq (λ bad → read-lower v
          (sym (cong (coHomFun∙ 67 (v .fst)) (G.generator-restriction j)) ∙ bad))
