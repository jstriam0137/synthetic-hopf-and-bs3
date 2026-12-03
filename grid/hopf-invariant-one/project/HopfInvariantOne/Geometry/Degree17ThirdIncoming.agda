{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17ThirdIncoming where

-- For the terminal degree-74 observation, its actual connecting-class
-- equation and the spherical vanishing of the third expression kill
-- the incoming differential in the secondary-window target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (isSetℕ; suc)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Col
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as Coord
import HopfInvariantOne.Geometry.Degree17ThirdSphericalReadout as Vanish
import HopfInvariantOne.Geometry.SphericalGeneratorKernel as Gen
import HopfInvariantOne.Geometry.RelativeFirstDifferentialKernels as Ker
import HopfInvariantOne.Geometry.SteenrodExpressionEvaluation as Deg
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)

module At {X : Pointed₀} {L : EM.EMCoordinates} (obs : EM.Observations X L) where
  module S = EM.Stage obs using (next; projection)
  module C = Cof.PointedArrow S.projection using (Cofiber; quotient)
  module P = LES.Sequence S.projection ℤ/2 74 using (connecting; quotient-connecting-zero)
  module On (g : Col.E.Generators (CohomologySquares C.Cofiber)) where
    third = Col.E.evaluate (CohomologySquares C.Cofiber) g Col.third
    module Terminal (one : EM.Observations S.next Coord.coordinates)
      (eq : (j : Fin 1) → P.connecting .fst ST.∣ one j ∣₂ ≡ third) where
      private
        restricted : (j : Fin 1) → coHomFun∙ 75 C.quotient third ≡ 0ₕ∙ 75
        restricted j = cong (coHomFun∙ {G = ℤ/2} 75 C.quotient) (sym (eq j)) ∙ P.quotient-connecting-zero ST.∣ one j ∣₂
        module G = Gen.At.On obs Coord.coordinates (λ _ → third) restricted
        module T = EM.Stage one using (projection)
        read : (j : Fin 1) (p : 74 ≡ 74) (q : S₊∙ 75 →∙ C.Cofiber) →
          coHomFun∙ 75 q (reduced-degree-map (cong suc p) third) ≡ 0ₕ∙ 75
        read j p q = cong (coHomFun∙ {G = ℤ/2} 75 q)
          (cong (λ h → reduced-degree-map h third) (isSetℕ 75 75 (cong suc p) refl)
           ∙ Deg.DegreeTransport.degree-refl third) ∙ Vanish.vanishes g q
      module K = Ker.At T.projection S.projection 71 using (pinned)
      zero : (x : πAb 72 (fiber∙ S.projection) .fst) → isInKer K.pinned x
      zero = G.With.Reads.differential-zero (one , eq) 71 read
