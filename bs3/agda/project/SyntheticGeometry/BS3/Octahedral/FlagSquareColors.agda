{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FlagSquareColors where

-- The original square coordinates read the actual diagonal consensus:
-- constant sides have their named pole and normal sides are mixed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; side-at; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)
import SyntheticGeometry.BS3.Octahedral.DiagonalColor as DG
import SyntheticGeometry.BS3.Octahedral.FlagNormal as N
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as NL
import SyntheticGeometry.BS3.Physical.SquareLabels as SQ
import SyntheticGeometry.BS3.TwoPointSymmetry as Two

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Normal = NL.Marked U i d using (sides; corners; labels)
  module Label = SQ.Labels (Signs U i) (signs-locally U i) using (flip; flip-square)
  module Color = DG.Coloring (Axes U) (Signs U) (Poles U d)
    (axes-counted (torsor-shape U)) (shape-inhabited (torsor-shape U))
    (others-counted (torsor-shape U)) (others-inhabited (torsor-shape U))
    (two-discrete (poles-locally U d)) (side-at U d)
    using (color; module Edge)
  poles = orientation-at-vertex U d i

  corner-color : (b : Bool) (s : Signs U i)
    → let c = Normal.corners .fst (b , s) in side-at U d (fst (fst c)) (snd c) ≡ poles .fst s
  corner-color b s = N.side-transfer U d i _ s

  side-value : (s : Signs U i) (j : S.OtherAxis (Axes U) i)
    → side-at U d (fst j) (Normal.sides .fst (inr s) j) ≡ poles .fst s
  side-value s j = N.side-transfer U d i (fst j) s

  normal-value : (b : Bool) (j : S.OtherAxis (Axes U) i)
    → side-at U d (fst j) (Normal.sides .fst (inl b) j)
      ≡ poles .fst (Label.flip b (Normal.labels .fst j))
  normal-value b j = N.side-transfer U d i (fst j) (Label.flip b (Normal.labels .fst j))

  constant-side : (s : Signs U i)
    → Color.Edge.value i (Normal.sides .fst (inr s)) ≡ inl (poles .fst s)
  constant-side s = Color.Edge.all-value i (Normal.sides .fst (inr s)) (poles .fst s) (side-value s)

  flip-equiv : Bool → Signs U i ≃ Signs U i
  flip-equiv b = isoToEquiv (iso (Label.flip b) (Label.flip b) (Label.flip-square b) (Label.flip-square b))
  normal-poles : Bool → S.OtherAxis (Axes U) i ≃ Poles U d
  normal-poles b = compEquiv Normal.labels (compEquiv (flip-equiv b) poles)

  mixed-side : (b : Bool) → Color.Edge.value i (Normal.sides .fst (inl b)) ≡ inr tt
  mixed-side b = Color.Edge.mixed-in i (Normal.sides .fst (inl b)) λ { (u , h) →
    Two.Swap.different (Poles U d) (poles-locally U d) u
      (sym (sym (secEq (normal-poles b) (Two.Swap.flip (Poles U d) (poles-locally U d) u))
        ∙ sym (normal-value b (invEq (normal-poles b) (Two.Swap.flip (Poles U d) (poles-locally U d) u)))
        ∙ h (invEq (normal-poles b) (Two.Swap.flip (Poles U d) (poles-locally U d) u)))) }
