{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.DetectedObservationPreventsLift where

-- A sphere representative detecting a finite EM observation has no
-- lift in the image of the corresponding homotopy-group projection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.Degree17TerminalCoordinate as Coord
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Rep
open import HopfInvariantOne.Geometry.HomotopyLES using (πAbMap)

module At {X : Pointed₀} (one : EM.Observations X Coord.coordinates) where
  private module T = EM.Stage one using (next; projection)
  abstract
    no-lift : (z : S₊∙ 74 →∙ X) → ¬ (coHomFun∙ 74 z ST.∣ one fzero ∣₂ ≡ 0ₕ∙ 74)
      → ¬ isInIm (πAbMap 72 T.projection) (Rep.At.cl 72 z)
    no-lift z nz im = PT.rec isProp⊥
      (λ { (h , eq) → nz (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 74)
        (funExt λ x → cong (one fzero .fst) (sym (cong (λ f → f .fst x) eq))
          ∙ cong (λ v → v fzero) (h .fst x .snd)))) }) (Rep.At.factor 72 T.projection z im)
