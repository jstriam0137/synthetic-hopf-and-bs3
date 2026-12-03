{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17EightSourceCycle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (isSetℕ; suc; _∸_; znots)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
import HopfInvariantOne.Geometry.Degree17EightRealized as Joint
import HopfInvariantOne.Geometry.Degree17EightSphereBoundaries as Rows
import HopfInvariantOne.Geometry.Degree17RelationFamily as Family
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import Cubical.Data.Empty as Bottom
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree16SecondSphericalRead as Read
import HopfInvariantOne.Geometry.SphericalGeneratorKernel as Gen
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SteenrodExpressionEvaluation as Deg
import HopfInvariantOne.Geometry.RelativeFirstDifferentialKernels as Ker

module At (r : Five.At.Stage.R.RealizationData 59) where
  private
    module G = Five.At.Stage.R.Chosen 59 r using (module S; layer-generator)
    module I = Sphere.Initial 59 using (module S)
    module F = Cof.PointedArrow G.S.projection using (Cofiber)
    module O = Rows.At r using (boundary; restricts)
    module T = Gen.At.On (r .fst) Family.coordinates O.boundary O.restricts
    read : (j : Fin 8) (p : Family.shift (j .fst) ≡ 74) (q : S₊∙ 75 →∙ F.Cofiber) →
      coHomFun∙ 75 q (reduced-degree-map (cong suc p) (O.boundary j)) ≡ 0ₕ∙ 75
    read (0 , _) p q = Bottom.rec (znots (cong (_∸ 60) p))
    read (1 , _) p q = Bottom.rec (znots (cong (_∸ 62) p))
    read (2 , _) p q = Bottom.rec (znots (cong (_∸ 63) p))
    read (3 , _) p q = Bottom.rec (znots (cong (_∸ 66) p))
    read (4 , _) p q = Bottom.rec (znots (cong (_∸ 67) p))
    read (5 , _) p q = Bottom.rec (znots (cong (_∸ 68) p))
    read (6 , ok) p q = cong (coHomFun∙ {G = ℤ/2} 75 q) (cong (λ t → reduced-degree-map t (O.boundary (6 , ok)))
      (isSetℕ 75 75 (cong suc p) refl) ∙ Deg.DegreeTransport.degree-refl (O.boundary (6 , ok))) ∙ Read.vanishes G.layer-generator q
    read (7 , _) p q = Bottom.rec (znots (cong (_∸ 74) (sym p)))
    read (suc (suc (suc (suc (suc (suc (suc (suc n))))))) , ()) p q

  module With (s : Joint.At.E.Realization r) where
    private module S = EM.Stage {L = Family.coordinates} (s .fst) using (projection)
    module K = Ker.At S.projection G.S.projection 71 using (pinned)
    source-cycles : (x : πAb 72 (fiber∙ G.S.projection) .fst) → isInKer K.pinned x
    source-cycles = T.With.Reads.differential-zero s 71 read
