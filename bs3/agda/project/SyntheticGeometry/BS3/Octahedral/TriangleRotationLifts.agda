{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.TriangleRotationLifts where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; _or_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
open import SyntheticGeometry.BS3.Octahedral.BinaryTriangleDetection using (or-true)
import SyntheticGeometry.BS3.Octahedral.BinaryOctahedral as B
import SyntheticGeometry.BS3.Octahedral.Action as A
import SyntheticGeometry.BS3.Octahedral.Rotations as R
import SyntheticGeometry.BS3.Octahedral.Orbits as O

quarter edge third conjugator : R.Rotation
quarter = R.quotient B.a
edge = R.quotient B.u
third = R.quotient B.c
conjugator = R.quotient (B.elt 1 0 2)

pole : A.Vertex
pole = A.z-axis , true

either-equal : (r s t : R.Rotation)
  → (R.rotation-eqb r s or R.rotation-eqb r t) ≡ true → (r ≡ s) ⊎ (r ≡ t)
either-equal r s t e with or-true (R.rotation-eqb r s) (R.rotation-eqb r t) e
... | inl p = inl (R.rotation-eqb-sound r s p)
... | inr p = inr (R.rotation-eqb-sound r t p)

private
  test-quarter : R.Rotation → Bool
  test-quarter g = implies (A.vertex-eqb (R.act (R.inverse g) pole) pole)
    (R.rotation-eqb (R.compose g g) R.identity
      or (R.rotation-eqb g quarter or R.rotation-eqb g (R.inverse quarter)))

  table-quarter : R.rotation-exhaustion .all test-quarter ≡ true
  table-quarter = refl

quarter-options : (g : R.Rotation) → R.act (R.inverse g) pole ≡ pole
  → (R.compose g g ≡ R.identity → Empty.⊥)
  → (g ≡ quarter) ⊎ (g ≡ R.inverse quarter)
quarter-options g fixes non-square = choose
  (or-true (R.rotation-eqb (R.compose g g) R.identity)
    (R.rotation-eqb g quarter or R.rotation-eqb g (R.inverse quarter))
    (implies-sound _ _ (R.rotation-exhaustion .sound test-quarter table-quarter g)
      (cong (λ v → A.vertex-eqb v pole) fixes)))
  where
  choose : (R.rotation-eqb (R.compose g g) R.identity ≡ true)
    ⊎ ((R.rotation-eqb g quarter or R.rotation-eqb g (R.inverse quarter)) ≡ true)
    → (g ≡ quarter) ⊎ (g ≡ R.inverse quarter)
  choose (inl p) = Empty.rec (non-square (R.rotation-eqb-sound _ _ p))
  choose (inr p) = either-equal g quarter (R.inverse quarter) p

private
  test-flag : R.Rotation → Bool
  test-flag g = implies (eq-fin 3 (R.act-axis (R.inverse g) A.z-axis) A.z-axis)
    (implies (O.diagonal-eqb (O.diagonal-act (R.inverse g) O.main-diagonal) O.main-diagonal)
      (R.rotation-eqb g R.identity or R.rotation-eqb g edge))

  table-flag : R.rotation-exhaustion .all test-flag ≡ true
  table-flag = refl

flag-options : (g : R.Rotation)
  → R.act-axis (R.inverse g) A.z-axis ≡ A.z-axis
  → O.diagonal-act (R.inverse g) O.main-diagonal ≡ O.main-diagonal
  → (g ≡ R.identity) ⊎ (g ≡ edge)
flag-options g ax di = either-equal g R.identity edge
  (implies-sound _ _
    (implies-sound _ _ (R.rotation-exhaustion .sound test-flag table-flag g)
      (cong (λ a → eq-fin 3 a A.z-axis) ax))
    (cong (λ d → O.diagonal-eqb d O.main-diagonal) di))

conjugate-edge : R.compose (R.compose conjugator edge) (R.inverse conjugator) ≡ R.compose quarter third
conjugate-edge = refl

third-order : R.compose (R.compose third third) third ≡ R.identity
third-order = refl

edge-square : R.compose edge edge ≡ R.identity
edge-square = refl
