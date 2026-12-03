{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17EightTargetComparison where

-- The eight inputs are the eight coordinate cohomology classes of
-- the second observation's EM product pulled back by layer evaluation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRealized as Eight
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Col
import HopfInvariantOne.Geometry.Degree17TerminalTargetMap as Map
import HopfInvariantOne.Geometry.FiniteEMTower as Tower
import HopfInvariantOne.Geometry.CofiberCounit as Cof
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)

module Coordinates {X : Pointed₀} (obs : Tower.Observations X Col.coordinates) where
  private
    module S = Tower.Stage {X = X} {L = Col.coordinates} obs using (projection; layer-evaluation)
    module C = Cof.PointedArrow S.projection using (Cofiber)
    read : (j : Fin 8) → Tower.EMProduct Col.coordinates →∙ EM∙ ℤ/2 (Col.shift (j .fst))
    read j = (λ x → x j) , refl
  generators : Col.E.Generators (CohomologySquares C.Cofiber)
  generators j = coHomFun∙ (Col.shift (j .fst)) S.layer-evaluation ST.∣ read j ∣₂

module At (r : Five.At.Stage.R.RealizationData 59) (s : Eight.At.E.Realization r) where
  private module G = Five.At.Stage.R.Chosen 59 r using (module S)
  open Map.At.Second.On r {L = Col.coordinates} (s .fst) (Coordinates.generators {X = G.S.next} (s .fst)) public using (module Terminal)
