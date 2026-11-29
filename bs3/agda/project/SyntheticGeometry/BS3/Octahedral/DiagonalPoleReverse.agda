{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalPoleReverse where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; not≢const; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.Action
open import SyntheticGeometry.BS3.Octahedral.Rotations
open import SyntheticGeometry.BS3.Octahedral.OrientedDiagonals
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as W
import SyntheticGeometry.BS3.Octahedral.PolygonTurnsFinite as F

abstract
  opposite-equivariant : (r : Rotation) (p : Oriented)
    → F.opposite (oriented-act r p) ≡ oriented-act r (F.opposite p)
  opposite-equivariant r p = check-equality (product-exhaustion rotation-exhaustion oriented-exhaustion)
    oriented-eqb oriented-eqb-sound (λ { (r , p) → F.opposite (oriented-act r p) })
    (λ { (r , p) → oriented-act r (F.opposite p) }) refl (r , p)
  finite-inverse : (p : Oriented) (j : Axis)
    → F.hex-axis (F.opposite p) j ≡ F.hex-axis p (F.hex-axis p j)
  finite-inverse p j = check-equality (product-exhaustion oriented-exhaustion (fin-exhaustion 3))
    (eq-fin 3) (eq-fin-sound 3) (λ { (p , j) → F.hex-axis (F.opposite p) j })
    (λ { (p , j) → F.hex-axis p (F.hex-axis p j) }) refl (p , j)

module Marked (U : Base) (d : Diagonals U) (s : Poles U d) where
  opposite-face : Faces U
  opposite-face = (λ t → F.opposite (fst (fst s) t)) , λ r t →
    cong F.opposite (snd (fst s) r t) ∙ opposite-equivariant r (fst (fst s) t)
  abstract
    opposite : Poles U d
    opposite = opposite-face , (Σ≡Prop (λ _ → isPropΠ2 λ _ _ → isSet× isSetBool isSetBool _ _) refl ∙ snd s)
    opposite-face-readback : fst opposite ≡ opposite-face
    opposite-face-readback = refl
    pole-apart : ¬ (s ≡ opposite)
    pole-apart h = PT.rec Empty.isProp⊥ (λ t → not≢const (snd (fst (fst s) t))
      (sym (cong (λ p → snd (fst (fst p) t)) h))) (W.Facts.inhabited U)
    inverse-axis : (j : Axes U) → W.axis-cycle U (fst opposite) j
      ≡ W.axis-cycle U (fst s) (W.axis-cycle U (fst s) j)
    inverse-axis j = Σ≡Prop (λ _ → isPropΠ2 λ _ _ → isSetFin _ _)
      (funExt λ t → finite-inverse (fst (fst s) t) (fst j t))
