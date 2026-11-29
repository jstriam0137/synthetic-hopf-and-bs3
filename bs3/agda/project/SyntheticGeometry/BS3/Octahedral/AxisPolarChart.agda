{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.AxisPolarChart where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl)
open import Cubical.HITs.S1.Base using (S¹; base; loop)
import Cubical.HITs.S1.Properties as Circle
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as Join
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.BS3.Cellular.PolygonTourTransfer as Transfer
import SyntheticGeometry.BS3.Octahedral.AxisTours as Tours
import SyntheticGeometry.BS3.Octahedral.AxisHalfWalk as H
import SyntheticGeometry.BS3.Octahedral.AxisPolygonMonodromy as Mono
import SyntheticGeometry.BS3.Octahedral.AxisEquatorCells as Cells
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
import SyntheticGeometry.BS3.Octahedral.AxisAntipode as AA
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti
import SyntheticGeometry.BS3.Polar.PolygonSemicircles as P
open import SyntheticGeometry.BS3.Polar.Base using (PolarChart; polar-sphere)
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)

module Marked (U : Base) (i : Axes U) where
  T : TwoPointSets
  T = Signs U i , signs-locally U i
  Raw : Type
  Raw = Cells.Model.Polygon (Axes U) (Signs U) i
  Equator : Type
  Equator = AP.axis-equator U i
  raw-reflection : Raw → Raw
  raw-reflection = Tours.Family.reflection U i
  reflection : Equator → Equator
  reflection = fst (AA.axis-equator-reflection U i)
  subdivision : Raw ≃ Equator
  subdivision = Mono.Chart.subdivision (Axes U) (Signs U) i (torsor-shape U) (signs-locally U)
    (Mono.Chart.Anti.origin-parameters (Axes U) (Signs U) i (torsor-shape U) (signs-locally U))
  boundary : (x : Raw) → fst subdivision (raw-reflection x) ≡ reflection (fst subdivision x)
  boundary x = sym (substCommSlice
    (Mono.Chart.raw (Axes U) (Signs U) i (torsor-shape U) (signs-locally U))
    (Mono.Chart.Anti.equator (Axes U) (Signs U) i (torsor-shape U) (signs-locally U))
    (λ p → fst (Mono.Chart.subdivision (Axes U) (Signs U) i (torsor-shape U) (signs-locally U) p))
    (Mono.Chart.Anti.signed-loop (Axes U) (Signs U) i (torsor-shape U) (signs-locally U)) x)
  arc : Signs U i → (y : Equator) → y ≡ reflection y
  arc = H.Marked.halfwalk U i
  arc-at : (s : Signs U i) (x : Raw)
    → arc s (fst subdivision x) ≡ cong (fst subdivision) (Tours.Family.arc U i s x) ∙ boundary x
  arc-at s = Mono.Chart.Transfer.halfwalk-at (Axes U) (Signs U) i (torsor-shape U) (signs-locally U)
    (H.Marked.raw-halfwalk U i s)
  abstract
    actual-tour : Transfer.MereTour (Signs U i) Equator reflection arc
    actual-tour = Transfer.Transfer.transfer subdivision raw-reflection reflection boundary
      (Tours.Family.arc U i) arc arc-at (Tours.Family.tour U i)
  tour-map : (y : Equator) (labels : Bool ≃ Signs U i) (z : S¹)
    → Circle.rec y (arc (fst labels true) y ∙ sym (arc (fst labels false) y)) z
      ≡ P.Arcs.polygon-tour T Equator reflection arc y labels z
  tour-map y labels base = refl
  tour-map y labels (loop k) = refl
  abstract
    tour : P.Arcs.Tour T Equator reflection arc
    tour = PT.map (λ { (y , labels , e) → y , labels , subst isEquiv (funExt (tour-map y labels)) e }) actual-tour
  polar-chart : PolarChart (FlagFamily U) (fst (Anti.reflection U))
  polar-chart = P.Arcs.WithTour.polygon-polar-chart T Equator reflection arc tour
    (FlagFamily U) (fst (Anti.reflection U)) (AP.coordinate-poles U i) (AA.coordinate-equivariant U i)
  pole-labels : Signs U i ≃ fst (fst (fst polar-chart))
  pole-labels = idEquiv (Signs U i)
  pole-readback : (s : Signs U i)
    → fst (fst (snd polar-chart)) (F.realization-vertex (inl (i , s))) ≡ Join.inl s
  pole-readback s = cong
    (fst (P.Arcs.WithTour.polar-semicircle-sphere T Equator reflection arc tour))
    (AP.coordinate-corner U i s)

axis-polar-chart : (U : Base) (i : Axes U) → PolarChart (FlagFamily U) (fst (Anti.reflection U))
axis-polar-chart = Marked.polar-chart
