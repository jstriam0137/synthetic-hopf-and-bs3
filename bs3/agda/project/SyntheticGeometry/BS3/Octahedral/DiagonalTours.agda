{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalTours where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.HITs.S1.Base using (base)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.S1.Properties as Circle
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Octahedral.DiagonalTour as T
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfWalk as H
import SyntheticGeometry.BS3.Octahedral.DiagonalTourSigns as S
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as Mixed
import SyntheticGeometry.BS3.Octahedral.DiagonalPolygonOrientation as O
import SyntheticGeometry.BS3.Octahedral.DiagonalPolygonMonodromy as Mono
import SyntheticGeometry.BS3.Octahedral.DiagonalCircle as CircleShapes
open import SyntheticGeometry.BS3.TwoPointLabels
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)

module Family (U : Base) (d : Diagonals U) where
  module Model = Mixed.Model (Axes U) (Poles U d) (Signs U) (λ j → fst (orientation-at-vertex U d j))
  reflection : Model.Polygon → Model.Polygon
  reflection = subst
    (Mono.Chart.raw (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
      (torsor-shape U) (poles-locally U d) (signs-locally U))
    (Mono.Chart.Motion.signed-loop (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
      (torsor-shape U) (poles-locally U d) (signs-locally U))
  arc : (s : Poles U d) → (y : Model.Polygon) → y ≡ reflection y
  arc = H.Marked.raw-halfwalk U d
  Tour : Type
  Tour = PT.∥ Σ[ y ∈ Model.Polygon ] Σ[ labels ∈ (Bool ≃ Poles U d) ]
    isEquiv (Circle.rec y (arc (fst labels true) y ∙ sym (arc (fst labels false) y))) ∥₁
  at : (s : Poles U d) → Model.Corner → Tour
  at s x = PT.∣ G.vertex (inl x) ,
    pair-equiv (poles-locally U d) (S.Marked.opposite U d s) s (S.Marked.pole-apart U d s) ,
    T.Marked.At.tour-is-equiv U d s x ∣₁
  select : Poles U d → Model.Node → Model.Corner
  select s (inl x) = x
  select s (inr f) = Model.corner (O.Marked.Directed.outgoing U d s (inr f))
  corners : Poles U d → Model.Polygon → PT.∥ Model.Corner ∥₁
  corners s (G.vertex v) = PT.∣ select s v ∣₁
  corners s (G.edge z k) = PT.squash₁ PT.∣ select s (Model.source z) ∣₁
    PT.∣ select s (Model.target z) ∣₁ k
  choose-pole : Poles U d → Tour
  choose-pole s = PT.rec PT.squash₁ (at s)
    (PT.rec PT.squash₁ (λ e → corners s (invEq e base))
      (CircleShapes.mixed-circles (Signs U) (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d)))
  tour : Tour
  tour = PT.rec PT.squash₁ choose-pole (PT.map (λ e → invEq e true) (poles-locally U d))
