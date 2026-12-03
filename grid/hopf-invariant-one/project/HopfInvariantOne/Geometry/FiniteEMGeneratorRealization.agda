{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteEMGeneratorRealization where

-- Finite actual cohomology cycles in the preceding layer determine a
-- merely existing next EM-coordinate stage.  The actual resulting layer
-- differential takes every coordinate fundamental class to the supplied
-- boundary.  This is the geometric generator-lifting step of realization.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (uncurry)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRed; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.FiniteEMTower
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CohomologyLayerComplex as LC

module GeneratorStep {A B : Pointed₀} (previous : A →∙ B) (L : EMCoordinates)
  (boundaries : (j : Fin (EMCoordinates.count L))
    → coHomRed (suc (EMCoordinates.degree L j)) ℤ/2 (PointedArrow.Cofiber previous))
  (cycles : (j : Fin (EMCoordinates.count L))
    → coHomFun∙ (suc (EMCoordinates.degree L j)) (PointedArrow.quotient previous) (boundaries j)
      ≡ 0ₕ∙ (suc (EMCoordinates.degree L j))) where

  module Previous (j : Fin (EMCoordinates.count L)) = LES.Sequence previous ℤ/2 (EMCoordinates.degree L j)

  CoordinateLift : (j : Fin (EMCoordinates.count L)) → Type₀
  CoordinateLift j = Σ[ observation ∈ (A →∙ EM∙ ℤ/2 (EMCoordinates.degree L j)) ]
    (Previous.connecting j .fst ST.∣ observation ∣₂ ≡ boundaries j)

  merely-coordinate : (j : Fin (EMCoordinates.count L)) → PT.∥ CoordinateLift j ∥₁
  merely-coordinate j = PT.rec PT.squash₁
    (uncurry (ST.elim (λ _ → isSetΠ λ _ → isProp→isSet PT.squash₁)
      (λ observation equal → PT.∣ observation , equal ∣₁)))
    (Previous.kernel-quotient-image-connecting j (boundaries j) (cycles j))

  RealizationData : Type₀
  RealizationData = Σ[ observations ∈ Observations A L ]
    ((j : Fin (EMCoordinates.count L))
      → Previous.connecting j .fst ST.∣ observations j ∣₂ ≡ boundaries j)

  merely-realize : PT.∥ RealizationData ∥₁
  merely-realize = PT.map (λ lifts → (λ j → lifts j .fst) , (λ j → lifts j .snd))
    (finite-choice CoordinateLift merely-coordinate)

  module Chosen (realization : RealizationData) where
    observations = realization .fst
    module S = Stage observations
    module C = PointedArrow S.projection
    module D (j : Fin (EMCoordinates.count L)) = LC.Differential S.projection previous ℤ/2 (EMCoordinates.degree L j)

    coordinate-map : (j : Fin (EMCoordinates.count L))
      → EMProduct L →∙ EM∙ ℤ/2 (EMCoordinates.degree L j)
    coordinate-map j = (λ x → x j) , refl

    coordinate-fundamental : (j : Fin (EMCoordinates.count L))
      → coHomRed (EMCoordinates.degree L j) ℤ/2 (EMProduct L)
    coordinate-fundamental j = ST.∣ coordinate-map j ∣₂

    layer-generator : (j : Fin (EMCoordinates.count L))
      → coHomRed (EMCoordinates.degree L j) ℤ/2 C.Cofiber
    layer-generator j = coHomFun∙ (EMCoordinates.degree L j) S.layer-evaluation (coordinate-fundamental j)

    generator-restriction : (j : Fin (EMCoordinates.count L))
      → coHomFun∙ (EMCoordinates.degree L j) C.quotient (layer-generator j)
        ≡ ST.∣ observations j ∣₂
    generator-restriction j = cong ST.∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM (EMCoordinates.degree L j)) refl)

    differential-on-generator : (j : Fin (EMCoordinates.count L))
      → D.differential j .fst (layer-generator j) ≡ boundaries j
    differential-on-generator j = cong (Previous.connecting j .fst) (generator-restriction j)
      ∙ realization .snd j

    geometric-differential-on-generator : (j : Fin (EMCoordinates.count L))
      → D.geometric-pullback j .fst (layer-generator j) ≡ boundaries j
    geometric-differential-on-generator j =
      sym (cong (λ h → h .fst (layer-generator j)) (D.differential-is-layer-pullback j))
      ∙ differential-on-generator j
