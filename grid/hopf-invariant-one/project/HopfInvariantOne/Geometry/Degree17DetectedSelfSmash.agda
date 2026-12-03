{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17DetectedSelfSmash where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Group.Base using (π'Gr≅πGr; ∙Π; ∙Π∘∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17SelfSmashAttachments as Attach
import HopfInvariantOne.Geometry.Degree17SelfSmashZero as Abs
import HopfInvariantOne.Geometry.Degree17AttachingPairLifts as Pair
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.Degree17SecondLayerExpressions as Col
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Rep
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)

module At (hs : HSpace (S₊∙ 7)) (r : Five.At.Stage.R.RealizationData 59) where
  private
    module S = Attach.Fields (Attach.actual hs) using (first; second; low-bound; high-bound; first-detects; second-detects; double-zero)
    module I = Sphere.Initial 59 using (module S)
    module G = Five.At.Stage.R.Chosen 59 r using (module S; layer-generator)
    module H = LES.Sequence G.S.projection ℤ/2 74 using (connecting)
    module Q = Cof.PointedArrow G.S.projection using (Cofiber)
    module D = Pair.At S.first S.second S.low-bound S.high-bound S.first-detects S.second-detects r using (Lower; lower-exists; module On)
    module K = AbGroupStr (πAb 72 (S₊∙ 60) .snd)
    project = I.S.projection ∘∙ G.S.projection
  module On (q : coHomRed 74 ℤ/2 G.S.next)
    (boundary : H.connecting .fst q ≡ Col.E.evaluate (Real.CohomologySquares Q.Cofiber) G.layer-generator Col.relation16) where
    record Result : Type₀ where
      field
        factor : S₊∙ 74 →∙ G.S.next
        detected : ¬ (coHomFun∙ 74 factor q ≡ 0ₕ∙ 74)
        projects : project ∘∙ factor ≡ S.first ∘∙ S.second
    abstract
      exists : PT.∥ Result ∥₁
      exists = PT.rec PT.squash₁ (λ v → PT.map (to-result v) (D.On.exists v)) D.lower-exists
        where
        to-result : (v : D.Lower) → D.On.Factor v → Result
        to-result v z .Result.factor = z .fst
        to-result v z .Result.detected = D.On.Evaluation.detects v z q boundary
        to-result v z .Result.projects = ∘∙-assoc I.S.projection G.S.projection (z .fst)
          ∙ cong (I.S.projection ∘∙_) (z .snd) ∙ sym (∘∙-assoc I.S.projection (v .fst) S.second)
          ∙ cong (_∘∙ S.second) (v .snd)
      double-absolute : (v : Result) → K._+_ (Rep.At.cl 72 (project ∘∙ Result.factor v))
        (Rep.At.cl 72 (project ∘∙ Result.factor v)) ≡ K.0g
      double-absolute v = cong₂ K._+_ (cong (Rep.At.cl 72) (Result.projects v)) (cong (Rep.At.cl 72) (Result.projects v))
        ∙ S.double-zero
