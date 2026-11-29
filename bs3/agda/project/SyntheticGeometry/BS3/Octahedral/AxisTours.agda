{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisTours where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.S1.Properties as Circle
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.Octahedral.SignedFlags as Signed
import SyntheticGeometry.BS3.Octahedral.AxisTour as T
import SyntheticGeometry.BS3.Octahedral.AxisHalfWalk as H
import SyntheticGeometry.BS3.Octahedral.AxisTourSigns as S
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as Cells
import SyntheticGeometry.BS3.Octahedral.AxisPolygonMonodromy as Mono
open import SyntheticGeometry.BS3.TwoPointLabels
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes using (others-inhabited)

module Family (U : Base) (i : Axes U) where
  module Model = Cells.Model (Axes U) (Signs U) i
  reflection : Model.Polygon → Model.Polygon
  reflection = subst
    (Mono.Chart.raw (Axes U) (Signs U) i (torsor-shape U) (signs-locally U))
    (Mono.Chart.Anti.signed-loop (Axes U) (Signs U) i (torsor-shape U) (signs-locally U))
  arc : (s : Signs U i) → (y : Model.Polygon) → y ≡ reflection y
  arc = H.Marked.raw-halfwalk U i
  Tour : Type
  Tour = PT.∥ Σ[ y ∈ Model.Polygon ] Σ[ labels ∈ (Bool ≃ Signs U i) ]
    isEquiv (Circle.rec y (arc (fst labels true) y ∙ sym (arc (fst labels false) y))) ∥₁
  at-point : (s : Signs U i) (x : Model.Corner)
    → isEquiv (Circle.rec (G.vertex (inl x))
      (arc s (G.vertex (inl x)) ∙ sym (arc (S.Marked.opposite U i s) (G.vertex (inl x)))))
  at-point = T.Marked.At.tour-is-equiv U i
  at : (s : Signs U i) → Model.Corner → Tour
  at s x = PT.∣ G.vertex (inl x) ,
    pair-equiv (signs-locally U i) (S.Marked.opposite U i s) s (S.Marked.pole-apart U i s) ,
    at-point s x ∣₁
  choose-axis : (s : Signs U i) → (j : Signed.OtherAxis (Axes U) i) → Tour
  choose-axis s j = PT.rec PT.squash₁ (λ (a : Signs U (fst j)) → at s (j , a))
    (PT.map (λ e → invEq e true) (signs-locally U (fst j)))
  choose-pole : Signs U i → Tour
  choose-pole s = PT.rec PT.squash₁ (choose-axis s) (others-inhabited (torsor-shape U) i)
  tour : Tour
  tour = PT.rec PT.squash₁ choose-pole (PT.map (λ e → invEq e true) (signs-locally U i))
