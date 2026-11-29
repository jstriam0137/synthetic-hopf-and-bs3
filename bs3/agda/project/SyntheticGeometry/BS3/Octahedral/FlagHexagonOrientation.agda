{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FlagHexagonOrientation where

-- Lift the finite normal/turn equation to the actual torsor coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; isSetBool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl)
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals; diagonals-set)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; side-at; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
open import SyntheticGeometry.BS3.Octahedral.OrientedDiagonals using (choose)
import SyntheticGeometry.BS3.Octahedral.DiagonalPoleReverse as Reverse
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as Turns
import SyntheticGeometry.BS3.Octahedral.PolygonTurnsFinite as FiniteTurns
import SyntheticGeometry.BS3.Octahedral.FlagNormalFinite as FiniteNormal
import SyntheticGeometry.BS3.Octahedral.FlagNormal as Normal
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as Labels
import SyntheticGeometry.BS3.Octahedral.NormalHexagonOrientation as Finite

module Marked (U : Base) (i : Axes U) (d : Diagonals U) (s : Poles U d) where
  module Opposite = Reverse.Marked U d s using (opposite; opposite-face; opposite-face-readback; pole-apart)
  other = Turns.Marked.cycle-other U (s .fst) i
  module Swap = Two.Swap (Poles U d) (poles-locally U d) using (flip)
  abstract
    normal-opposite : side-at U d (other .fst) (Normal.normal-sign U i d other) ≡ Opposite.opposite
    normal-opposite = Σ≡Prop (λ _ → diagonals-set U _ _)
      (Σ≡Prop (λ _ → isPropΠ2 λ _ _ → isSet× (isSet× isSetBool isSetBool) isSetBool _ _)
        (funExt at))
      where
      at : (t : T.carrier U)
        → choose (d .fst t) (FiniteNormal.component (d .fst t) (i .fst t)
            (FiniteTurns.hex-axis (s .fst .fst t) (i .fst t)))
          ≡ Opposite.opposite .fst .fst t
      at t = cong (λ dd → choose dd (FiniteNormal.component dd (i .fst t)
            (FiniteTurns.hex-axis (s .fst .fst t) (i .fst t))))
          (sym (cong (λ dd → dd .fst t) (s .snd)))
        ∙ Finite.normal-opposite (s .fst .fst t) (i .fst t)
        ∙ sym (cong (λ p → p .fst t) Opposite.opposite-face-readback)

    opposite-swap : Opposite.opposite ≡ Swap.flip s
    opposite-swap = sym (cong fst (Two.others-contractible (poles-locally U d) s .snd
      (Opposite.opposite , Opposite.pole-apart)))

    normal-swap : side-at U d (other .fst) (Normal.normal-sign U i d other) ≡ Swap.flip s
    normal-swap = normal-opposite ∙ opposite-swap

    normal-side-swap : side-at U d (other .fst)
      (Labels.Marked.sides U i d .fst (inl true) other) ≡ Swap.flip s
    normal-side-swap = cong (side-at U d (other .fst)) (Labels.Marked.positive-normal U i d other)
      ∙ normal-swap
