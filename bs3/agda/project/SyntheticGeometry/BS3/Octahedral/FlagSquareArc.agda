{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FlagSquareArc where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_; false≢true)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr; isSet⊎)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.S1.Base using (S¹; base; loop)
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphFunctor as GF
import SyntheticGeometry.BS3.Cellular.PolygonWeights as W
import SyntheticGeometry.BS3.Cellular.PolygonCounts as Count
import SyntheticGeometry.BS3.Cellular.CircleCollapse as Collapse
import SyntheticGeometry.BS3.Physical.SquareSubdivision as Sub
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as L
import SyntheticGeometry.BS3.Octahedral.FlagNormalReversal as Rev
import SyntheticGeometry.BS3.Octahedral.FlagSquareWalk as Flags
import SyntheticGeometry.BS3.Octahedral.AxisHalfWalkCore as Core
import SyntheticGeometry.BS3.Octahedral.AxisHalfWalk as Half
import SyntheticGeometry.BS3.Octahedral.AxisTour as Tour
import SyntheticGeometry.BS3.Octahedral.AxisTourSigns as Signs

module Marked (U : Base) (i : Axes U) (s : Signs U i) (d : Diagonals U) where
  module C = Core.Marked U i s using (Corner; Side; Dart; Node; corner-of; flag-bit;
    square-outgoing; set-corner; set-side; period; module Directed; module Opposite; module Model; module C)
  module H = Half.Marked U i s using (module Weights; raw-halfwalk; raw-halfwalk-vertex; module Motion)
  module TourData = Tour.Marked U i s using (q; circle; discrete-corner; module At)
  module F = Flags.Marked U i d using (first; second; third; fourth; corner-read; module Signed)
  module Bits = F.Signed s using (first-negative; second-positive; third-negative; fourth-positive)
  module Labels = L.Marked U i d using (corners; sides; nodes; edges; source-square; target-square)
  module Small = Sub.Subdivision Bool (Signs U i) using (Graph; diagram)
  q = TourData.q
  normal : C.Side
  normal = Labels.sides .fst (inl true)
  anchor : C.Corner
  anchor = C.corner-of (F.first q)
  module At = TourData.At anchor using (weight; positive; negative; first-count; second-count)
  weight = At.weight
  read : C.Model.Polygon → S¹
  read = W.collapse {D = C.C.incidence-diagram} weight
  read-is-equiv : isEquiv read
  read-is-equiv = Collapse.detects TourData.circle (G.vertex (inl anchor))
    (G.vertex (C.Opposite.h (inl anchor))) At.positive At.negative read refl refl
    At.first-count At.second-count
  read-equiv : C.Model.Polygon ≃ S¹
  read-equiv = read , read-is-equiv

  relabel : GF.Morphism Small.diagram C.C.incidence-diagram
  GF.vertices relabel = Labels.nodes .fst
  GF.edges relabel = Labels.edges .fst
  GF.left relabel = Labels.source-square
  GF.right relabel ((b , p) , true) = Labels.target-square ((b , p) , true)
  GF.right relabel ((b , p) , false) = Labels.target-square ((b , p) , false)
  ascend : (b : Bool) (p : Signs U i)
    → Path Small.Graph (G.vertex (inr (inl b))) (G.vertex (inr (inr p)))
  ascend b p = sym (G.edge ((b , p) , true)) ∙ G.edge ((b , p) , false)
  normal-four-darts : Path C.Model.Polygon (G.vertex (inr normal))
    (G.vertex (Labels.nodes .fst (inr (inl false))))
  normal-four-darts = cong (GF.realize relabel) (ascend true q ∙ sym (ascend false q))
  endpoint : Labels.nodes .fst (inr (inl false)) ≡ C.Opposite.h (inr normal)
  endpoint = sym (Rev.Marked.node-commutes U i d (inr (inl true)))

  module Counting = Count.Count C.Corner C.Side C.Dart C.corner-of fst C.flag-bit C.square-outgoing
    C.Directed.outgoing-corner C.Directed.outgoing-side (isSet⊎ C.set-corner C.set-side) anchor TourData.discrete-corner
  module Positive = Counting.Positive C.Directed.starts C.Directed.stops
  enters : C.corner-of (C.square-outgoing .fst (inr normal)) ≡ anchor
  enters = cong C.corner-of
    (cong (invEq C.Directed.side-bit) (ΣPathP (refl , sym Bits.first-negative))
      ∙ retEq C.Directed.side-bit (F.first q))
  first-corner : C.corner-of (F.second q) ≡ anchor
  first-corner = F.corner-read s q true false ∙ sym (F.corner-read s q true true)
  last-corner : ¬ (C.corner-of (F.fourth q) ≡ anchor)
  last-corner p = false≢true (cong fst (invEq (congEquiv Labels.corners)
    (sym (F.corner-read s q false true) ∙ p ∙ F.corner-read s q true true)))
  first-weight : weight (F.first q) ≡ refl
  first-weight = cong (λ b → if b then Counting.vertex-weight anchor else refl) Bits.first-negative
  second-weight : weight (F.second q) ≡ loop
  second-weight = cong (λ b → if b then Counting.vertex-weight (C.corner-of (F.second q)) else refl)
      Bits.second-positive
    ∙ cong Counting.vertex-weight first-corner ∙ Counting.hit
  third-weight : weight (F.third q) ≡ refl
  third-weight = cong (λ b → if b then Counting.vertex-weight (C.corner-of (F.third q)) else refl) Bits.third-negative
  fourth-weight : weight (F.fourth q) ≡ refl
  fourth-weight = cong (λ b → if b then Counting.vertex-weight (C.corner-of (F.fourth q)) else refl)
      Bits.fourth-positive
    ∙ Counting.miss (C.corner-of (F.fourth q)) last-corner

  private
    x₀ x₁ x₂ x₃ x₄ : C.Node
    x₀ = inr normal
    x₁ = C.C.next x₀
    x₂ = C.C.next x₁
    x₃ = C.C.next x₂
    x₄ = C.C.next x₃
    wt = W.Directed.weight C.Corner C.Side C.Dart C.corner-of fst C.square-outgoing
      C.Directed.outgoing-corner C.Directed.outgoing-side weight
    sum-four : H.Weights.sum weight 4 x₀ ≡ wt x₀ ∙ wt x₁ ∙ wt x₂ ∙ wt x₃ ∙ refl
    sum-four = H.Weights.sum-step weight 3 x₀
      ∙ cong (wt x₀ ∙_) (H.Weights.sum-step weight 2 x₁)
      ∙ cong (λ p → wt x₀ ∙ wt x₁ ∙ p) (H.Weights.sum-step weight 1 x₂)
      ∙ cong (λ p → wt x₀ ∙ wt x₁ ∙ wt x₂ ∙ p) (H.Weights.sum-step weight 0 x₃)
      ∙ cong (λ p → wt x₀ ∙ wt x₁ ∙ wt x₂ ∙ wt x₃ ∙ p) (H.Weights.sum-zero weight x₄)
    at₀ : wt x₀ ≡ refl
    at₀ = Positive.side-weight normal
    at₁ : wt x₁ ≡ loop
    at₁ = Positive.corner-weight _ ∙ cong Counting.vertex-weight enters ∙ Counting.hit
    at₂ : wt x₂ ≡ refl
    at₂ = Positive.side-weight _
    at₃ : wt x₃ ≡ refl
    at₃ = Positive.corner-weight _
      ∙ cong (λ a → Counting.vertex-weight (Counting.after-side a)) enters
      ∙ Counting.miss (Counting.after-side anchor) (Signs.Marked.no-return U i s anchor .fst)
    clean : refl ∙ loop ∙ refl ∙ refl ∙ refl ≡ loop
    clean = sym (lUnit (loop ∙ refl ∙ refl ∙ refl))
      ∙ cong (loop ∙_) (sym (lUnit (refl ∙ refl)) ∙ sym (lUnit refl))
      ∙ sym (rUnit loop)
  actual-weight : cong read (H.Weights.corrected-half 4 (inr normal)
    (C.Opposite.h (inr normal)) (C.period (inr normal))) ≡ loop
  actual-weight = H.Weights.corrected-weight weight 4 (inr normal)
      (C.Opposite.h (inr normal)) (C.period (inr normal))
    ∙ sum-four
    ∙ (λ k → at₀ k ∙ at₁ k ∙ at₂ k ∙ at₃ k ∙ refl) ∙ clean

  ascent-weight : (b : Bool)
    → cong (λ x → read (GF.realize relabel x)) (ascend b q)
      ≡ sym (weight (Labels.edges .fst ((b , q) , true)))
        ∙ weight (Labels.edges .fst ((b , q) , false))
  ascent-weight b = cong-∙ (λ x → read (GF.realize relabel x))
      (sym (G.edge ((b , q) , true))) (G.edge ((b , q) , false))
    ∙ cong₂ _∙_ (cong sym (W.image-edge relabel weight ((b , q) , true)))
      (W.image-edge relabel weight ((b , q) , false))
  four-weight : cong read normal-four-darts ≡ loop
  four-weight = cong-∙ (λ x → read (GF.realize relabel x)) (ascend true q) (sym (ascend false q))
    ∙ cong₂ _∙_ (ascent-weight true) (cong sym (ascent-weight false))
    ∙ (λ k → (sym (first-weight k) ∙ second-weight k)
      ∙ sym (sym (fourth-weight k) ∙ third-weight k))
    ∙ cong₂ _∙_ (sym (lUnit loop)) (cong sym (sym (lUnit refl)))
    ∙ sym (rUnit loop)

  abstract
    flagged-square-half : H.Weights.corrected-half 4 (inr normal)
      (C.Opposite.h (inr normal)) (C.period (inr normal))
      ≡ normal-four-darts ∙ cong G.vertex endpoint
    flagged-square-half = invEq (congEquiv (congEquiv read-equiv))
      (actual-weight ∙ sym (cong-∙ read normal-four-darts (cong G.vertex endpoint)
        ∙ cong (_∙ refl) four-weight ∙ sym (rUnit loop)))

