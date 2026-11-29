{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FlagNormal where

-- The actual torsor-equivariant normal, its diagonal transport, and the
-- normal-label equivalence between the other axes and the marked signs.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; false≢true)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_; isProp¬)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.Action
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as Turns
import SyntheticGeometry.BS3.Octahedral.DiagonalPoles as Poles
import SyntheticGeometry.BS3.Octahedral.FlagNormalFinite as N

private
  vertex-path : {U : Base} {v w : Vertices U} → ((t : T.carrier U) → fst v t ≡ fst w t) → v ≡ w
  vertex-path p = Σ≡Prop (λ _ → isPropΠ2 λ _ _ → isSet× isSetFin isSetBool _ _) (funExt p)
  axis-path : {U : Base} {i j : Axes U} → ((t : T.carrier U) → fst i t ≡ fst j t) → i ≡ j
  axis-path p = Σ≡Prop (λ _ → isPropΠ2 λ _ _ → isSetFin _ _) (funExt p)

normal-sign : (U : Base) (i : Axes U) (d : Diagonals U) (j : S.OtherAxis (Axes U) i)
  → Signs U (fst j)
normal-sign U i d j =
  ((λ t → N.component (fst d t) (fst i t) (fst (fst j) t)) , λ r t →
    cong₃ N.component (snd d r t) (snd i r t) (snd (fst j) r t)
      ∙ N.component-equivariant r (fst d t) (fst i t) (fst (fst j) t)
        (λ p → Turns.Marked.axis-apart U i j t (sym p))) , axis-path (λ _ → refl)

on-face : (U : Base) (d : Diagonals U) (v : Vertices U) (j : Axes U) → Signs U j
on-face U d v j =
  ((λ t → N.on-face (fst d t) (fst v t) (fst j t)) , λ r t →
    cong₃ N.on-face (snd d r t) (snd v r t) (snd j r t)
      ∙ N.face-equivariant r (fst d t) (fst v t) (fst j t)) , axis-path (λ _ → refl)

private
  roundtrip : (U : Base) (d : Diagonals U) (i j : Axes U) (v : Signs U i)
    → on-face U d (fst (on-face U d (fst v) j)) i ≡ v
  roundtrip U d i j v = Σ≡Prop (λ _ → axes-set U _ _) (vertex-path λ t →
    cong (N.on-face (fst d t) (N.on-face (fst d t) (fst (fst v) t) (fst j t)))
      (sym (cong (λ i → fst i t) (snd v)))
      ∙ N.face-roundtrip (fst d t) (fst (fst v) t) (fst j t))

diagonal-transfer : (U : Base) (d : Diagonals U) (i j : Axes U) → Signs U i ≃ Signs U j
diagonal-transfer U d i j = isoToEquiv (iso
  (λ v → on-face U d (fst v) j) (λ v → on-face U d (fst v) i)
  (roundtrip U d j i) (roundtrip U d i j))

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  Other = S.OtherAxis (Axes U) i
  shared-axis : Signs U i → Axes U
  shared-axis s = (λ t → N.plus-axis (fst d t) (fst (fst s) t)) , λ r t →
    cong₂ N.plus-axis (snd d r t) (snd (fst s) r t)
      ∙ N.plus-equivariant r (fst d t) (fst (fst s) t)

  private
    raw-other : (d : Diagonal) (v : Vertex) → ¬ (N.plus-axis d v ≡ fst v)
    raw-other d v p = false≢true (sym (N.plus-other d v)
      ∙ cong (λ j → eq-fin 3 j (fst v)) p ∙ Turns.eq-fin-reflexive 3 (fst v))

  shared : Signs U i → Other
  shared s = shared-axis s , λ p → PT.rec Empty.isProp⊥
    (λ t → raw-other (fst d t) (fst (fst s) t)
      (cong (λ i → fst i t) p ∙ sym (cong (λ i → fst i t) (snd s))))
    (Turns.Facts.inhabited U)

  label : Other → Signs U i
  label j = on-face U d (fst (normal-sign U i d j)) i

  label-shared : (s : Signs U i) → label (shared s) ≡ s
  label-shared s = Σ≡Prop (λ _ → axes-set U _ _) (vertex-path λ t →
    cong (λ j → N.on-face (fst d t)
      (N.component (fst d t) j (N.plus-axis (fst d t) (fst (fst s) t))) j)
      (sym (cong (λ i → fst i t) (snd s)))
      ∙ N.normal-at-plus (fst d t) (fst (fst s) t))

  shared-label : (j : Other) → shared (label j) ≡ j
  shared-label j = Σ≡Prop (λ _ → isProp¬ _) (axis-path λ t →
    N.plus-at-normal (fst d t) (fst i t) (fst (fst j) t)
      (λ p → Turns.Marked.axis-apart U i j t (sym p)))

  normal-other-labels : Other ≃ Signs U i
  normal-other-labels = isoToEquiv (iso label shared label-shared shared-label)

  normal-readback : (j : Other)
    → diagonal-transfer U d i (fst j) .fst (normal-other-labels .fst j)
      ≡ normal-sign U i d j
  normal-readback j = roundtrip U d (fst j) i (normal-sign U i d j)


side-transfer : (U : Base) (d : Diagonals U) (i j : Axes U) (s : Signs U i)
  → Poles.side-at U d j (diagonal-transfer U d i j .fst s) ≡ Poles.side-at U d i s
side-transfer U d i j s = Σ≡Prop (λ _ → diagonals-set U _ _)
  (Σ≡Prop (λ _ → isPropΠ2 λ _ _ → isSet× (isSet× isSetBool isSetBool) isSetBool _ _)
    (funExt λ t → N.choose-face (fst d t) (fst (fst s) t) (fst j t)))
