{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.DiagonalOrientation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; _and_; isSetBool)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.Action
open import SyntheticGeometry.BS3.Octahedral.Rotations
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits

open import SyntheticGeometry.BS3.Octahedral.OrientedDiagonals

open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles

abstract
  origin-side-equiv : (d : Diagonals origin) (i : Axes origin) → isEquiv (side-at origin d i)
  origin-side-equiv d i = subst isEquiv (funExt compare) (snd comparison)
    where
    coordinates : Signs origin i ≃ Bool
    coordinates = compEquiv (sign-chart i)
      (bool-permutation (positive (fst diagonals-at-origin d) (fst axes-at-origin i)))
    comparison : Signs origin i ≃ Poles origin d
    comparison = compEquiv coordinates (invEquiv (pole-chart d))
    compare : (v : Signs origin i) → fst comparison v ≡ side-at origin d i v
    compare v = cong (invEq (pole-chart d)) (sym (origin-side-coordinates d i v))
      ∙ retEq (pole-chart d) (side-at origin d i v)

  side-is-equiv : (U : Base) (d : Diagonals U) (i : Axes U) → isEquiv (side-at U d i)
  side-is-equiv U = PT.rec (isPropΠ2 λ d i → isPropIsEquiv (side-at U d i))
    (λ p → subst (λ U → (d : Diagonals U) (i : Axes U) → isEquiv (side-at U d i)) p origin-side-equiv)
    (T.path-from-origin U)

orientation-at-vertex : (U : Base) (d : Diagonals U) (i : Axes U) → Signs U i ≃ Poles U d
orientation-at-vertex U d i = side-at U d i , side-is-equiv U d i
