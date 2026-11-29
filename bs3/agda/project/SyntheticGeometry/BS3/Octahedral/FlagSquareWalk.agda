{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FlagSquareWalk where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; not; notnot; isSetBool; true≢false; false≢true)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
import Cubical.Data.Sum as Sum
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
open import Cubical.Functions.Embedding using (isEmbedding→Inj)
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck
open import SyntheticGeometry.BS3.Octahedral.BooleanReflection
open import SyntheticGeometry.BS3.Octahedral.Action using (Vertex)
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonal; Diagonals; diagonal-exhaustion)
open import SyntheticGeometry.BS3.Octahedral.Rotations using (positive-frame)
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignCoordinates using (coordinate-axis)
import SyntheticGeometry.BS3.Octahedral.Action as Action
import SyntheticGeometry.BS3.Octahedral.PolygonTurnsFinite as Finite
import SyntheticGeometry.BS3.Octahedral.PolygonTurns as Turns
import SyntheticGeometry.BS3.Octahedral.FlagNormalFinite as Normal
import SyntheticGeometry.BS3.Octahedral.FlagNormal as N
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as L
import SyntheticGeometry.BS3.Octahedral.AxisPolygonOrientation as Orientation
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as Cells
import SyntheticGeometry.BS3.Octahedral.AxisTourSigns as Signs

abstract
  start-bit : (d : Diagonal) (p : Vertex)
    → positive-frame p (Normal.component d (p .fst) (Normal.plus-axis d p))
      (Normal.component d (p .fst) (Finite.third (p .fst) (Normal.plus-axis d p))) ≡ true
  start-bit d p = check-equality (product-exhaustion diagonal-exhaustion Action.vertex-exhaustion)
    bool-eqb bool-eqb-sound
    (λ { (d , p) → positive-frame p (Normal.component d (p .fst) (Normal.plus-axis d p))
      (Normal.component d (p .fst) (Finite.third (p .fst) (Normal.plus-axis d p))) })
    (λ _ → true) refl (d , p)

private
  bool-complement : (a b : Bool) → ¬ (a ≡ b) → b ≡ not a
  bool-complement true true n = Empty.rec (n refl)
  bool-complement true false n = refl
  bool-complement false true n = refl
  bool-complement false false n = Empty.rec (n refl)

complementary : {X K : Type} (pair : X ≃ (K × Bool)) (a b : X)
  → ¬ (a ≡ b) → pair .fst a .fst ≡ pair .fst b .fst
  → pair .fst b .snd ≡ not (pair .fst a .snd)
complementary pair a b apart same = bool-complement _ _
  (λ p → apart (invEq (congEquiv pair) (ΣPathP (same , p))))

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Labels = L.Marked U i d using (labels; corners; sides; edges; nodes; positive-normal; source-square)
  first second third fourth : Signs U i → Cells.Model.Dart (Axes U) (Signs U) i
  first p = Labels.edges .fst ((true , p) , true)
  second p = Labels.edges .fst ((true , p) , false)
  third p = Labels.edges .fst ((false , p) , false)
  fourth p = Labels.edges .fst ((false , p) , true)
  corner-read : (s p : Signs U i) (b z : Bool)
    → Orientation.Marked.corner-of U i s (Labels.edges .fst ((b , p) , z))
      ≡ Labels.corners .fst (b , p)
  corner-read s p b z = isEmbedding→Inj Sum.isEmbedding-inl _ _
    (sym (Labels.source-square ((b , p) , z)))

  abstract
    first-on-normal : (p : Signs U i) → Orientation.Marked.flag-bit U i p (first p) ≡ true
    first-on-normal p = cong₂ (λ (v w : Vertices U) → Turns.Marked.Frame.orientation U (p .fst) v w)
      (cong fst (Labels.positive-normal j)) (cong fst (Labels.positive-normal (Turns.Marked.complement U i j)))
      ∙ PT.rec (isSetBool _ _) at (Turns.Facts.inhabited U)
      where
      j : S.OtherAxis (Axes U) i
      j = invEq Labels.labels p
      at : (t : T.carrier U)
        → Turns.Marked.Frame.orientation U (p .fst)
          (N.normal-sign U i d j .fst)
          (N.normal-sign U i d (Turns.Marked.complement U i j) .fst) ≡ true
      at t = sym (Turns.Marked.Frame.orientation-at U (p .fst)
          (N.normal-sign U i d j .fst)
          (N.normal-sign U i d (Turns.Marked.complement U i j) .fst) t)
        ∙ cong (λ axis → positive-frame (p .fst .fst t)
            (Normal.component (d .fst t) axis (Normal.plus-axis (d .fst t) (p .fst .fst t)))
            (Normal.component (d .fst t) axis (Finite.third axis (Normal.plus-axis (d .fst t) (p .fst .fst t)))))
          (sym (coordinate-axis U t p))
        ∙ start-bit (d .fst t) (p .fst .fst t)

  module Signed (s : Signs U i) where
    module P = Orientation.Marked U i s
      using (flag-bit; corner-of; module Directed)
    q = Signs.Marked.opposite U i s
    abstract
      first-negative : P.flag-bit (first q) ≡ false
      first-negative = sym (notnot (P.flag-bit (first q)))
        ∙ cong not (sym (Signs.Marked.opposite-bit U i s (first q)) ∙ first-on-normal q)
      second-positive : P.flag-bit (second q) ≡ true
      second-positive = complementary P.Directed.corner-bit (first q) (second q)
        (λ p → true≢false (cong snd (invEq (congEquiv Labels.edges) p)))
        (corner-read s q true true ∙ sym (corner-read s q true false))
        ∙ cong not first-negative
      third-negative : P.flag-bit (third q) ≡ false
      third-negative = complementary P.Directed.side-bit (second q) (third q)
        (λ p → true≢false (cong (λ z → z .fst .fst) (invEq (congEquiv Labels.edges) p))) refl
        ∙ cong not second-positive
      fourth-positive : P.flag-bit (fourth q) ≡ true
      fourth-positive = complementary P.Directed.corner-bit (third q) (fourth q)
        (λ p → false≢true (cong snd (invEq (congEquiv Labels.edges) p)))
        (corner-read s q false false ∙ sym (corner-read s q false true))
        ∙ cong not third-negative

