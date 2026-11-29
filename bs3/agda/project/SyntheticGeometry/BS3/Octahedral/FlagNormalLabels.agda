{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FlagNormalLabels where

-- Explicit corner, side and flag coordinates for the actual axial square,
-- using the cross-product normal to distinguish its two normal sides.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Sum as Sum
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
import SyntheticGeometry.BS3.Octahedral.FlagNormal as N
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as A
import SyntheticGeometry.BS3.Physical.SquareLabels as SQ

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  Sign = Signs U i
  Other = S.OtherAxis (Axes U) i
  module Model = A.Model (Axes U) (Signs U) i using (Corner; Side; Dart; Node; source; target)
  module Normal = N.Marked U i d using (normal-other-labels; normal-readback)
  module Square = SQ.Flags Sign (signs-locally U i) using (corner-equiv; edge-equiv)
  module Labels = SQ.Labels Sign (signs-locally U i) using (flip; flip-square; label)
  labels = Normal.normal-other-labels
  transfer : (j : Other) → Sign ≃ Signs U (fst j)
  transfer j = N.diagonal-transfer U d i (fst j)

  private
    precompose : (Sign → Sign) ≃ (Other → Sign)
    precompose = isoToEquiv (iso (λ f j → f (labels .fst j))
      (λ f x → f (invEq labels x))
      (λ f → funExt λ j → cong f (retEq labels j))
      (λ f → funExt λ x → cong f (secEq labels x)))

  corners : (Bool × Sign) ≃ Model.Corner
  corners = compEquiv Square.corner-equiv
    (Σ-cong-equiv (invEquiv labels) (λ x → transfer (invEq labels x)))
  side-map : Bool ⊎ Sign → Model.Side
  side-map x j = transfer j .fst (Labels.label x (labels .fst j))
  abstract
    sides-is-equiv : isEquiv side-map
    sides-is-equiv = compEquiv (SQ.label-equiv Sign (signs-locally U i))
      (compEquiv precompose (equivΠCod transfer)) .snd
  sides : (Bool ⊎ Sign) ≃ Model.Side
  sides = side-map , sides-is-equiv
  edges : ((Bool × Sign) × Bool) ≃ Model.Dart
  edges = compEquiv Square.edge-equiv (≃-× sides (invEquiv labels))
  nodes : ((Bool × Sign) ⊎ (Bool ⊎ Sign)) ≃ Model.Node
  nodes = Sum.⊎-equiv corners sides

  positive-normal : (j : Other) → sides .fst (inl true) j ≡ N.normal-sign U i d j
  positive-normal = Normal.normal-readback

  constant-side : (s : Sign) (j : Other)
    → sides .fst (inr s) j ≡ N.on-face U d (fst s) (fst j)
  constant-side s j = refl

  source-square : (z : (Bool × Sign) × Bool)
    → nodes .fst (inl (fst z)) ≡ Model.source (edges .fst z)
  source-square ((b , x) , true) = cong inl (ΣPathP (refl ,
    cong (transfer (invEq labels (Labels.flip b x)) .fst)
      (sym (Labels.flip-square b x) ∙ cong (Labels.flip b) (sym (secEq labels (Labels.flip b x))))))
  source-square ((b , x) , false) = refl

  target-square : (z : (Bool × Sign) × Bool)
    → nodes .fst (inr (if snd z then inl (fst (fst z)) else inr (snd (fst z))))
      ≡ Model.target (edges .fst z)
  target-square ((b , x) , true) = refl
  target-square ((b , x) , false) = refl
