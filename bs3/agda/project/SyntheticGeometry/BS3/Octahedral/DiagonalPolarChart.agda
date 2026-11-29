{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalPolarChart where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inr)
open import Cubical.HITs.S1.Base using (S¹; base; loop)
import Cubical.HITs.S1.Properties as Circle
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as Join
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.BS3.Cellular.PolygonTourTransfer as Transfer
import SyntheticGeometry.BS3.Octahedral.DiagonalTours as Tours
import SyntheticGeometry.BS3.Octahedral.DiagonalHalfWalk as H
import SyntheticGeometry.BS3.Octahedral.DiagonalPolygonMonodromy as Mono
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as Mixed
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as DP
import SyntheticGeometry.BS3.Octahedral.DiagonalAntipodeTorsor as DA
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti
import SyntheticGeometry.BS3.Polar.PolygonSemicircles as P
open import SyntheticGeometry.BS3.Polar.Base using (PolarChart; polar-sphere)
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts using (torsor-shape)
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
open import SyntheticGeometry.BS3.Octahedral.DiagonalPoles using (Poles; poles-locally)
open import SyntheticGeometry.BS3.Octahedral.DiagonalOrientation using (orientation-at-vertex)

module Marked (U : Base) (d : Diagonals U) where
  T : TwoPointSets
  T = Poles U d , poles-locally U d
  Raw : Type
  Raw = Mixed.Model.Polygon (Axes U) (Poles U d) (Signs U) (λ j → fst (orientation-at-vertex U d j))
  Equator : Type
  Equator = DP.diagonal-equator U d
  raw-reflection : Raw → Raw
  raw-reflection = Tours.Family.reflection U d
  reflection : Equator → Equator
  reflection = fst (DA.diagonal-equator-reflection U d)
  subdivision : Raw ≃ Equator
  subdivision = Mono.Chart.subdivision (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
    (torsor-shape U) (poles-locally U d) (signs-locally U)
    (Mono.Chart.Motion.origin-parameters (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
      (torsor-shape U) (poles-locally U d) (signs-locally U))
  boundary : (x : Raw) → fst subdivision (raw-reflection x) ≡ reflection (fst subdivision x)
  boundary x = sym (substCommSlice
    (Mono.Chart.raw (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
      (torsor-shape U) (poles-locally U d) (signs-locally U))
    (Mono.Chart.Motion.equator (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
      (torsor-shape U) (poles-locally U d) (signs-locally U))
    (λ p → fst (Mono.Chart.subdivision (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
      (torsor-shape U) (poles-locally U d) (signs-locally U) p))
    (Mono.Chart.Motion.signed-loop (Axes U) (Poles U d) (Signs U) (orientation-at-vertex U d)
      (torsor-shape U) (poles-locally U d) (signs-locally U)) x)
  arc : Poles U d → (y : Equator) → y ≡ reflection y
  arc = H.Marked.halfwalk U d
  arc-at : (s : Poles U d) (x : Raw)
    → arc s (fst subdivision x) ≡ cong (fst subdivision) (Tours.Family.arc U d s x) ∙ boundary x
  arc-at s = Mono.Chart.Transfer.halfwalk-at (Axes U) (Poles U d) (Signs U)
    (orientation-at-vertex U d) (torsor-shape U) (poles-locally U d) (signs-locally U)
    (H.Marked.raw-halfwalk U d s)
  abstract
    actual-tour : Transfer.MereTour (Poles U d) Equator reflection arc
    actual-tour = Transfer.Transfer.transfer subdivision raw-reflection reflection boundary
      (Tours.Family.arc U d) arc arc-at (Tours.Family.tour U d)
  tour-map : (y : Equator) (labels : Bool ≃ Poles U d) (z : S¹)
    → Circle.rec y (arc (fst labels true) y ∙ sym (arc (fst labels false) y)) z
      ≡ P.Arcs.polygon-tour T Equator reflection arc y labels z
  tour-map y labels base = refl
  tour-map y labels (loop k) = refl
  abstract
    tour : P.Arcs.Tour T Equator reflection arc
    tour = PT.map (λ { (y , labels , e) → y , labels , subst isEquiv (funExt (tour-map y labels)) e }) actual-tour
  polar-chart : PolarChart (FlagFamily U) (fst (Anti.reflection U))
  polar-chart = P.Arcs.WithTour.polygon-polar-chart T Equator reflection arc tour
    (FlagFamily U) (fst (Anti.reflection U)) (DP.diagonal-poles U d) (DA.diagonal-equivariant U d)
  pole-labels : Poles U d ≃ fst (fst (fst polar-chart))
  pole-labels = idEquiv (Poles U d)
  pole-readback : (s : Poles U d)
    → fst (fst (snd polar-chart))
      (F.realization-vertex (inr (inr (λ j → invEq (orientation-at-vertex U d j) s)))) ≡ Join.inl s
  pole-readback s = cong
    (fst (P.Arcs.WithTour.polar-semicircle-sphere T Equator reflection arc tour))
    (DP.diagonal-center U d s)

diagonal-polar-chart : (U : Base) (d : Diagonals U) → PolarChart (FlagFamily U) (fst (Anti.reflection U))
diagonal-polar-chart = Marked.polar-chart
