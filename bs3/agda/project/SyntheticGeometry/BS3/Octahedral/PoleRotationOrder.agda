{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.PoleRotationOrder where

-- The fourth-power identity of every rotation fixing the actual signed
-- pole is checked against the complete literal 24-element table.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true)
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.Action as A
import SyntheticGeometry.BS3.Octahedral.TriangleRotationLifts as T

private
  fourth : R.Rotation → R.Rotation
  fourth g = R.compose (R.compose g g) (R.compose g g)
  test : R.Rotation → Bool
  test g = implies (A.vertex-eqb (R.act (R.inverse g) T.pole) T.pole)
    (R.rotation-eqb (fourth g) R.identity)
  table : R.rotation-exhaustion .all test ≡ true
  table = refl

pole-fourth : (g : R.Rotation) → R.act (R.inverse g) T.pole ≡ T.pole
  → R.compose (R.compose g g) (R.compose g g) ≡ R.identity
pole-fourth g fixed = R.rotation-eqb-sound _ _
  (implies-sound _ _ (R.rotation-exhaustion .sound test table g)
    (cong (λ v → A.vertex-eqb v T.pole) fixed))
