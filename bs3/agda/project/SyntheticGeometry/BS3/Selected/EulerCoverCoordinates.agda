{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.EulerCoverCoordinates where

-- Compare the literal Euler join coordinate with the retained selected
-- hemisphere cover.  Their circle vertices differ, so the full circle
-- homotopy and its generator square are proved before suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import Cubical.HITs.S1 as S1
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.EulerCoordinates as E
import SyntheticGeometry.BS3.Selected.EulerHopfInput as Input
import SyntheticGeometry.BS3.Selected.SuspendedComplexHopf as Hopf
import SyntheticGeometry.BS3.Selected.ProjectiveCoverChart as Cover
open import SyntheticGeometry.BS3.Polar.PlaneDoubleCofiber using (square-circle)
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)

private
  sigma : S.Susp Bool → E.Q
  sigma = S.Susp≃joinBool .fst
  circle-read : S1.S¹ → C
  circle-read = E.read ∘ square-circle .fst
  N : S.north ≡ S.south
  N = S.merid {A = Real} S.north
  T : S.north ≡ S.south
  T = S.merid {A = Real} S.south

  circle-generator : cong circle-read S1.loop ≡ sym T ∙ N
  circle-generator = congFunct (E.read ∘ sigma) (S.merid false) (sym (S.merid true))
    ∙ cong₂ _∙_
        (congFunct E.read (sym (J.push false true)) (J.push false false))
        (cong sym (congFunct E.read (sym (J.push true true)) (J.push true false)))
    ∙ cong₂ _∙_ (sym (rUnit refl)) (symDistr (sym N) T)
    ∙ sym (lUnit (sym T ∙ N))

  cancel-start : (sym N ∙ (N ∙ sym T)) ≡ sym T
  cancel-start = assoc (sym N) N (sym T)
    ∙ cong (_∙ sym T) (lCancel N) ∙ sym (lUnit (sym T))
  cancel-end : ((sym T ∙ N) ∙ sym N) ≡ sym T
  cancel-end = sym (assoc (sym T) N (sym N))
    ∙ cong (sym T ∙_) (rCancel N) ∙ sym (rUnit (sym T))

  circle-square : cong circle-read S1.loop ∙ sym N
    ≡ sym N ∙ cong decode S1.loop
  circle-square = cong (_∙ sym N) circle-generator ∙ cancel-end
    ∙ sym cancel-start ∙ cong (sym N ∙_) (sym inverse-generator-calibration)

  circle-comparison : (z : S1.S¹) → circle-read z ≡ decode z
  circle-comparison S1.base = sym N
  circle-comparison (S1.loop i) j = compPath→Square circle-square i j

circle-readback : (c : C) → E.read (square-circle .fst (encode c)) ≡ c
circle-readback c = circle-comparison (encode c) ∙ Iso.ret circle-iso c

chart : S.Susp C ≃ Input.Y
chart = compEquiv (Hopf.base-coordinate .fst) Cover.chart

private
  edge : (q : E.Q)
    → cong Input.read2 (J.push true q ∙ sym (J.push false q)) ≡ S.merid (E.read q)
  edge q = congFunct Input.read2 (J.push true q) (sym (J.push false q))
    ∙ sym (rUnit (S.merid (E.read q)))

read-chart : (s : S.Susp C) → Input.read2 (chart .fst s) ≡ s
read-chart S.north = refl
read-chart S.south = refl
read-chart (S.merid c i) j = (edge (square-circle .fst (encode c))
  ∙ cong S.merid (circle-readback c)) j i

chart-read : (y : Input.Y) → chart .fst (Input.read2 y) ≡ y
chart-read y = isoFunInjective (equivToIso E.read2-equivalence) _ _
  (read-chart (Input.read2 y))

encode-read : (y : Input.Y)
  → Cover.fiber-inclusion y ≡ Cover.cover (Hopf.base-coordinate .fst .fst (Input.read2 y))
encode-read y = cong Cover.fiber-inclusion (sym (chart-read y))
