{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17EightDetectedDouble where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomRed; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.Degree17DetectedSelfSmash as Pair
import HopfInvariantOne.Geometry.Degree17ThirdObservedLift as Double
import HopfInvariantOne.Geometry.Degree17EightRelationStage as Eight
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17ThirdExpression as T
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.SteenrodLayerRealization as Real
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Rep
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)

private
  j : Fin 8
  j = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
  module I = Sphere.Initial 59 using (module S)
  module H = AbGroupStr (πAb 72 (S₊∙ 60) .snd)
module At (hs : HSpace (S₊∙ 7)) (r : Five.At.Stage.R.RealizationData 59) where
  private
    module G = Five.At.Stage.R.Chosen 59 r using (module S)
    module E = Eight.At r using (module Next)
    project = I.S.projection ∘∙ G.S.projection
  module Chosen (s : E.Next.R.RealizationData) where
    private
      module R = E.Next.R.Chosen s using (module S; layer-generator; generator-restriction)
      module C = Cof.PointedArrow R.S.projection using (Cofiber; quotient)
      module P = LES.Sequence R.S.projection ℤ/2 74 using (connecting)
      module U = Pair.At.On hs r ST.∣ s .fst j ∣₂ (s .snd j) using (Result; exists; double-absolute)
      module V = Double.At project (s .fst) using (module On)
    third = T.E.evaluate (Real.CohomologySquares C.Cofiber) R.layer-generator T.third

    module With (w : coHomRed 74 ℤ/2 R.S.next) (boundary : P.connecting .fst w ≡ third) where
      Factor = S₊∙ 74 →∙ R.S.next
      Detected : Factor → Type₀
      Detected z = ¬ (coHomFun∙ 74 z w ≡ 0ₕ∙ 74)
      Zero : Factor → Type₀
      Zero z = Rep.At.cl 72 ((project ∘∙ R.S.projection) ∘∙ z) ≡ H.0g
      Result : Type₀
      Result = Σ[ z ∈ Factor ] (Detected z × Zero z)
      module Fields (z : Result) where
        factor = z .fst
        detected = z .snd .fst
        projects-zero = z .snd .snd
      private module Supply (v : U.Result) where
        u : S₊∙ 74 →∙ G.S.next
        u = U.Result.factor v
        read : ¬ (coHomFun∙ 74 u (coHomFun∙ 74 C.quotient (R.layer-generator j)) ≡ 0ₕ∙ 74)
        read bad = U.Result.detected v (sym (cong (coHomFun∙ 74 u) (R.generator-restriction j)) ∙ bad)
        module D = V.On u R.layer-generator w boundary read (U.double-absolute v) using (Result; module Fields; exists)
        render : D.Result → Result
        render z = D.Fields.factor z , D.Fields.detected z , D.Fields.absolute-zero z
        proof : PT.∥ Result ∥₁
        proof = PT.map render D.exists
      abstract
        exists : PT.∥ Result ∥₁
        exists = PT.rec PT.squash₁ Supply.proof U.exists
