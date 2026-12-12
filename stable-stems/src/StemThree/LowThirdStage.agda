{-# OPTIONS --safe --cubical --lossy-unification #-}
module StemThree.LowThirdStage where

-- The one remaining span lemma for construction of the three stages is
-- stated explicitly below. It concerns only the degree-24 restriction,
-- not any homotopy order or generation assertion. See HANDOFF.md for
-- its proof using the two-word stable basis in degree five.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.FiniteEMGeneratorRealization as Real
import StemThree.LowObservationExpressions as W
import StemThree.LowFirstStage as First
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import StemThree.LowSecondStage as Second
import StemThree.LowSyzygyClosure as Close

module At (r : First.Stage.R.RealizationData) (s : Second.At.Stage.R.RealizationData r) where
  module F = First.Stage.R.Chosen r
  module S = Second.At r
  module G = S.Stage.R.Chosen s
  module D = S.Stage.Chosen s
  module Z = Close.At F.C.Cofiber F.layer-generator
  z : coHomRed 24 ℤ/2 G.C.Cofiber
  z = W.T.evaluate (R.CohomologySquares G.C.Cofiber) G.layer-generator W.third
  restriction : coHomRed 24 ℤ/2 F.S.next
  restriction = coHomFun∙ 24 G.C.quotient z
  closes : LES.Sequence.connecting F.S.projection ℤ/2 24 .fst restriction ≡ 0ₕ∙ 25
  closes = D.differential-on-expression W.third ∙ Z.closes

  Span24 : Type₀
  Span24 = isSurjective (coHomHom∙ {G = ℤ/2} 24 F.C.quotient)
  module Realize (span : Span24) where
    restriction-zero : restriction ≡ 0ₕ∙ 24
    restriction-zero = LES.Sequence.connecting-injective-if-quotient-surjective F.S.projection ℤ/2 24 span restriction closes
    one : EM.EMCoordinates
    one .EM.EMCoordinates.count = 1
    one .EM.EMCoordinates.degree _ = 23
    module Last where
      RealizationData : Type₀
      RealizationData = Σ[ observations ∈ EM.Observations G.S.next one ]
        ((j : Fin 1) → LES.Sequence.connecting G.S.projection ℤ/2 23 .fst
          ST.∣ observations j ∣₂ ≡ z)
      abstract
        merely-realize : PT.∥ RealizationData ∥₁
        merely-realize = Real.GeneratorStep.merely-realize {A = G.S.next} {B = F.S.next}
          G.S.projection one (λ _ → z) (λ _ → restriction-zero)
    exists : PT.∥ Last.RealizationData ∥₁
    exists = Last.merely-realize
