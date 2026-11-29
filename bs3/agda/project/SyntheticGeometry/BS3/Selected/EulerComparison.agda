{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.EulerComparison where

-- The complete Euler longitude comparison gives an ordinary action on
-- the actual projective plane preserving the projection of the original
-- Cayley--Dickson product.  Every coordinate here is the retained Hopf
-- total-space coordinate, including its inverse readback.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)
import SyntheticGeometry.BS3.Selected.HopfStage as Stage
import SyntheticGeometry.BS3.Selected.HopfProjection as Projection
import SyntheticGeometry.BS3.Selected.SuspendedComplexHopf as Hopf
import SyntheticGeometry.BS3.Selected.ProjectiveCoverChart as Cover
import SyntheticGeometry.BS3.Selected.ProjectiveRotations as Rotations
import SyntheticGeometry.BS3.Selected.EulerCoordinates as Coordinates
import SyntheticGeometry.BS3.Selected.EulerCoverCoordinates as Reading
import SyntheticGeometry.BS3.Selected.EulerHopfInput as Input

base-cover : S.Susp Stage.C → Plane
base-cover = Cover.cover ∘ Hopf.base-coordinate .fst .fst

input-cover : (x : Stage.QuaternionicSpace)
  → Cover.fiber-inclusion (Input.input x) ≡ base-cover (Input.picture x)
input-cover x = Reading.encode-read (Input.input x)
  ∙ cong base-cover (Input.input-read x)

projection-picture : (x : S₊ 3)
  → Cover.cover (Hopf.sphere-eta .fst x)
    ≡ base-cover (Input.picture (invEq (Stage.join-circles-sphere3 .fst) x))
projection-picture x = cong base-cover
  (Projection.Complex.projection-picture (invEq (Stage.join-circles-sphere3 .fst) x))

action : S₊ 3 → Plane → Plane
action a = Rotations.projective-euler (invEq (Stage.join-circles-sphere3 .fst) a)

ProjectedProduct : Type₁
ProjectedProduct = Σ[ L ∈ (S₊ 3 → Plane → Plane) ]
  ((a x : S₊ 3) → L a (Cover.cover (Hopf.sphere-eta .fst x))
    ≡ Cover.cover (Hopf.sphere-eta .fst (Stage.sphere3-multiply a x)))

module FromEvaluation
  (evaluation : (a x : Stage.QuaternionicSpace)
    → Input.action a x ≡ Input.picture (Stage.quaternionic-multiply a x)) where

  join-comparison : (a x : Stage.QuaternionicSpace)
    → Rotations.projective-euler a (base-cover (Input.picture x))
      ≡ base-cover (Input.picture (Stage.quaternionic-multiply a x))
  join-comparison a x = cong (Rotations.projective-euler a) (sym (input-cover x))
    ∙ Reading.encode-read (Coordinates.R.euler a (Input.input x))
    ∙ cong base-cover (evaluation a x)

  preserves-projection : (a x : S₊ 3)
    → action a (Cover.cover (Hopf.sphere-eta .fst x))
      ≡ Cover.cover (Hopf.sphere-eta .fst (Stage.sphere3-multiply a x))
  preserves-projection a x = cong (action a) (projection-picture x)
    ∙ join-comparison a′ x′
    ∙ cong base-cover (sym (Projection.Complex.projection-picture product))
    ∙ sym (cong (base-cover ∘ Projection.Complex.projection)
        (retEq (Stage.join-circles-sphere3 .fst) product))
    where
    a′ = invEq (Stage.join-circles-sphere3 .fst) a
    x′ = invEq (Stage.join-circles-sphere3 .fst) x
    product = Stage.quaternionic-multiply a′ x′

  projected-product : ProjectedProduct
  projected-product = action , preserves-projection
