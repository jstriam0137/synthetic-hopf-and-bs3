{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
-- Adapted from StemThree.LowSecondStage for the seventh stem.
module StemSeven.HighSecondStage where

-- The actual second coordinate stage, with a deliberately small public
-- wrapper around the generator-realization theorem. The geometric cycle
-- calculation is checked independently in LowSecondCycles.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.FiniteEMGeneratorRealization as Generator
import HopfInvariantOne.Geometry.CohomologyLayerComplex as LC
import StemSeven.HighObservationExpressions as W
import StemSeven.HighFirstStage as First
import StemSeven.HighSecondCycles as Core

module At (r : First.Stage.R.RealizationData) where
  module P = Core.At r
  open P public using (module G; module F; cohom; degree; boundary; layer-closes; cycles)

  module Stage where
    module R where
      RealizationData : Type₀
      RealizationData = Σ[ observations ∈ EM.Observations G.S.next W.second ]
        ((j : Fin 4) → LES.Sequence.connecting G.S.projection ℤ/2 (degree j) .fst
          ST.∣ observations j ∣₂ ≡ boundary j)
      abstract
        merely-realize : PT.∥ RealizationData ∥₁
        merely-realize = Generator.GeneratorStep.merely-realize
          {A = G.S.next} {B = F.S.next} G.S.projection W.second boundary cycles
      module Chosen (s : RealizationData) where
        observations : EM.Observations G.S.next W.second
        observations = s .fst
        module S = EM.Stage observations using (next; q; projection; layer-evaluation)
        module C = Cof.PointedArrow S.projection using (Cofiber; quotient)
        coordinate-map : (j : Fin 4) → EM.EMProduct W.second →∙ EM∙ ℤ/2 (degree j)
        coordinate-map j = (λ x → x j) , refl
        layer-generator : (j : Fin 4) → coHomRed (degree j) ℤ/2 C.Cofiber
        layer-generator j = coHomFun∙ (degree j) S.layer-evaluation ST.∣ coordinate-map j ∣₂
        abstract
          generator-restriction : (j : Fin 4)
            → coHomFun∙ (degree j) C.quotient (layer-generator j) ≡ ST.∣ observations j ∣₂
          generator-restriction j = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (degree j)) refl)
          differential-on-generator : (j : Fin 4)
            → LC.Differential.differential S.projection G.S.projection ℤ/2 (degree j) .fst
                (layer-generator j) ≡ boundary j
          differential-on-generator j =
            cong (LES.Sequence.connecting G.S.projection ℤ/2 (degree j) .fst) (generator-restriction j)
            ∙ s .snd j
    module Chosen (s : R.RealizationData) where
      module H = R.Chosen s
      private
        source : Gr.SquareGroups
        source = Real.CohomologySquares H.C.Cofiber
        target : Gr.SquareGroups
        target = Gr.shift (Real.CohomologySquares G.C.Cofiber)
        actual : Gr.SquareMap source target
        actual = Real.layer-map H.S.projection G.S.projection
      abstract
        differential-on-expression : {d : ℕ} (t : W.T.Term d)
          → LC.Differential.differential H.S.projection G.S.projection ℤ/2 d .fst
              (W.T.evaluate source H.layer-generator t)
            ≡ W.T.evaluate target boundary t
        differential-on-expression t = W.T.map-evaluation actual H.layer-generator t
          ∙ W.T.generators-evaluation target _ boundary H.differential-on-generator t
  abstract
    exists : PT.∥ Stage.R.RealizationData ∥₁
    exists = Stage.R.merely-realize
