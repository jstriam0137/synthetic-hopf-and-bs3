{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.NormalizerWeightedEuler where

-- The actual weighted Euler meridian chart.  Its explicit four edge
-- markings and complete square are identified through the contractible
-- fiber of the whole join observation, at an untruncated sphere target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.ProjectivePlane using (two-point-origin)
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.ProjectiveRotations as Rotations
import SyntheticGeometry.BS3.Selected.EulerCoordinates as E
import SyntheticGeometry.BS3.Selected.EulerHopfInput as Input
import SyntheticGeometry.BS3.Selected.EulerActionLongitudes as Angles
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.EulerUniformSpecialization as Actual
import SyntheticGeometry.BS3.Selected.JoinMeridianCharts as Charts
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as Edges

module Rotation = Rotations.Construction two-point-origin using (Zturn; module A)
module Native = U.Transverse Bool using (native; mirror)
module Classifier = Charts.Source E.Q

weight : C → C → C
weight p = multiply (conjugate p)
weighted : C → Input.Y → S.Susp C
weighted p = Input.read2 ∘ Rotation.Zturn p
rotated : C → Input.Y → S.Susp C
rotated p = S.suspFun (weight p) ∘ Input.read2

turn-arc : (p : C) (q : E.Q)
  → cong (Rotation.Zturn p) (U.arc q) ≡ U.arc (Rotation.A.rotate p q)
turn-arc p q = congFunct (Rotation.Zturn p) (J.push true q) (sym (J.push false q))

explicit : (p : C) (q : E.Q)
  → cong (weighted p) (U.arc q) ≡ S.merid (weight p (E.read q))
explicit p q = cong (cong Input.read2) (turn-arc p q)
  ∙ Actual.Actual.edge (Rotation.A.rotate p q)
  ∙ cong S.merid (E.rotation-coordinate p q)

observation : C → Classifier.Observation (S.Susp C)
observation p = S.north , S.south , λ q → S.merid (weight p (E.read q))
unweighted-observation : Classifier.Observation (S.Susp C)
unweighted-observation = S.north , S.south , λ q → S.merid (E.read q)
unweighted-chart : Classifier.Charts unweighted-observation
unweighted-chart = Classifier.fixed Input.read2 (λ q → S.merid (E.read q)) Actual.Actual.edge
weighted-chart : (p : C) → Classifier.Charts (observation p)
weighted-chart p = Classifier.fixed (weighted p) (λ q → S.merid (weight p (E.read q))) (explicit p)
rotated-chart : (p : C) → Classifier.Charts (observation p)
rotated-chart p = Classifier.post-chart (S.suspFun (weight p)) unweighted-chart

whole-chart-comparison : (p : C) → weighted-chart p ≡ rotated-chart p
whole-chart-comparison p = Classifier.unique (weighted-chart p) (rotated-chart p)

SquareAt : C → C → Type₀
SquareAt p s = R.Oriented (S.merid (weight p S.north)) (S.merid (weight p S.south))
  (S.merid (weight p s)) (S.merid (weight p (S.invSusp s)))
send : (p s : C) → SquareAt p s
send p s = R.map-square (S.suspFun (weight p)) (Actual.actual-longitude s)

module At (p : C) (q : E.Q) (s : C) (cal : E.read q ≡ s) where
  module Read = Classifier.Reading (J.inl true) (J.inl false) q (Native.mirror q)
  reflection = Actual.Actual.reflected q ∙ cong S.invSusp cal

  normalized : Classifier.Charts (observation p) → SquareAt p s
  normalized chart = Edges.change refl refl (cong S.merid (cong (weight p) cal))
    (cong S.merid (cong (weight p) reflection)) (Read.action chart (Native.native q))

  private
    base : R.Oriented (S.merid S.north) (S.merid S.south) (S.merid s) (S.merid (S.invSusp s))
    base = Edges.change refl refl (cong S.merid cal) (cong S.merid reflection)
      (Read.action unweighted-chart (Native.native q))

    base-reading : base ≡ Actual.Actual.at-input s q cal
    base-reading = Edges.extend-two (Actual.Actual.edge (J.inl true))
      (Actual.Actual.edge (J.inl false)) (Actual.Actual.edge q) (Actual.Actual.edge (Native.mirror q))
      (cong S.merid cal) (cong S.merid reflection) (R.map-square Input.read2 (Native.native q))

    rotated-reading : normalized (rotated-chart p) ≡ send p s
    rotated-reading = cong
        (Edges.change refl refl (cong S.merid (cong (weight p) cal))
          (cong S.merid (cong (weight p) reflection)))
        (sym (Read.post-action (S.suspFun (weight p)) unweighted-chart (Native.native q)))
      ∙ sym (Edges.map-change (S.suspFun (weight p)) refl refl
          (cong S.merid cal) (cong S.merid reflection)
          (Read.action unweighted-chart (Native.native q)))
      ∙ cong (R.map-square (S.suspFun (weight p)))
          (base-reading ∙ Actual.Actual.input-independent s q (Input.longitude s) cal (Input.longitude-read s))

  painted : SquareAt p s
  painted = Edges.mapped (weighted p) (explicit p (J.inl true)) (explicit p (J.inl false))
    (explicit p q ∙ cong S.merid (cong (weight p) cal))
    (explicit p (Native.mirror q) ∙ cong S.merid (cong (weight p) reflection)) (Native.native q)

  normalized-painted : normalized (weighted-chart p) ≡ painted
  normalized-painted = Edges.extend-two (explicit p (J.inl true)) (explicit p (J.inl false))
    (explicit p q) (explicit p (Native.mirror q))
    (cong S.merid (cong (weight p) cal)) (cong S.merid (cong (weight p) reflection))
    (R.map-square (weighted p) (Native.native q))

  computes : painted ≡ send p s
  computes = sym normalized-painted
    ∙ cong normalized (whole-chart-comparison p) ∙ rotated-reading

at-meridian : (p : C) (q : E.Q) (s : C) (cal : E.read q ≡ s)
  → At.painted p q s cal ≡ send p s
at-meridian = At.computes

transverse-input : (a b c d : C)
  → E.read (Rotation.A.rotate (Angles.inner a b) (Input.longitude (Input.ratio c d)))
    ≡ Angles.index a b c d
transverse-input a b c d = E.rotation-coordinate (Angles.inner a b) (Input.longitude (Input.ratio c d))
  ∙ cong (weight (Angles.inner a b)) (Input.longitude-read (Input.ratio c d))

weighted-transverse : (a b c d : C)
  → At.painted (Angles.outer a b)
      (Rotation.A.rotate (Angles.inner a b) (Input.longitude (Input.ratio c d)))
      (Angles.index a b c d) (transverse-input a b c d)
    ≡ send (Angles.outer a b) (Angles.index a b c d)
weighted-transverse a b c d = at-meridian (Angles.outer a b)
  (Rotation.A.rotate (Angles.inner a b) (Input.longitude (Input.ratio c d)))
  (Angles.index a b c d) (transverse-input a b c d)
