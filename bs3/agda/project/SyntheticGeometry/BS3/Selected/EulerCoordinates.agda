{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.EulerCoordinates where

-- The actual Euler and original Cayley--Dickson pole rows have the same
-- suspension coordinates.  All longitude ratios use the selected
-- multiplication's own inverse right translations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.ProjectivePlane using (two-point-origin)
open import SyntheticGeometry.BS3.Selected.Circle
open import SyntheticGeometry.BS3.Selected.BRPhaseProjection using (commute; ratio-scaled)
open import SyntheticGeometry.BS3.Selected.EulerCircleCoordinates public
  using (Q; read; read-equivalence; rotation-coordinate; flip-read)
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Selected.JoinSuspensionCoordinate as Coordinate
import SyntheticGeometry.BS3.Selected.ProjectiveRotations as Rotations
import SyntheticGeometry.BS3.Selected.HopfProjection as Hopf
import SyntheticGeometry.BS3.Selected.HopfStage as Original

Y = Jn.join Bool Q
read2 : Y → S.Susp C
read2 = S.suspFun read ∘ Coordinate.Coordinate.collapse Q
read2-equivalence : Y ≃ S.Susp C
read2-equivalence = compEquiv (Coordinate.Coordinate.equivalence Q) (S.congSuspEquiv read-equivalence)

read2-natural : (f : Q → Q) (g : C → C) (h : (z : Q) → read (f z) ≡ g (read z)) (z : Y)
  → read2 (Jn.join→ (λ b → b) f z) ≡ S.suspFun g (read2 z)
read2-natural f g h (Jn.inl true) = refl
read2-natural f g h (Jn.inl false) = refl
read2-natural f g h (Jn.inr z) = refl
read2-natural f g h (Jn.push true z i) j = S.merid (h z j) i
read2-natural f g h (Jn.push false z i) = refl

axial : C → S.Susp C → S.Susp C
axial c = S.suspFun (multiply (conjugate (multiply c c)))
reflected : S.Susp C → S.Susp C
reflected = S.invSusp ∘ S.suspFun conjugate

read2-flip : (z : Y) → read2 (Jn.join→ not (λ q → q) z) ≡ S.invSusp (read2 z)
read2-flip z = cong (S.suspFun read) (Coordinate.Coordinate.flip Q z)
  ∙ Coordinate.inversion-natural read (Coordinate.Coordinate.collapse Q z)

private
  mirror : Q → Q
  mirror = Jn.join→ not (λ b → b)
  split-X : (z : Y) → Jn.join→ not mirror z
    ≡ Jn.join→ not (λ q → q) (Jn.join→ (λ b → b) mirror z)
  split-X (Jn.inl b) = refl
  split-X (Jn.inr q) = refl
  split-X (Jn.push b q i) = refl

read-X : (z : Y) → read2 (Jn.join→ not mirror z) ≡ reflected (read2 z)
read-X z = cong read2 (split-X z)
  ∙ read2-flip (Jn.join→ (λ b → b) mirror z)
  ∙ cong S.invSusp (read2-natural mirror conjugate flip-read z)

module R = Rotations.Construction two-point-origin using (Zturn; Xhalf; euler; module A)

read-X-actual : (z : Y) → read2 (R.Xhalf z) ≡ reflected (read2 z)
read-X-actual z = cong (λ f → read2 (Jn.join→ f (Jn.join→ f (λ b → b)) z))
    (funExt (Two.flip-bool (two-point-origin .snd))) ∙ read-X z

euler-real : (c : C) (z : Y) → read2 (R.euler (Jn.inl c) z) ≡ axial c (read2 z)
euler-real c = read2-natural (R.A.rotate (multiply c c))
  (multiply (conjugate (multiply c c))) (rotation-coordinate (multiply c c))

euler-imaginary : (b : C) (z : Y)
  → read2 (R.euler (Jn.inr b) z) ≡ axial (conjugate b) (reflected (read2 z))
euler-imaginary b z = read2-natural (R.A.rotate (multiply (conjugate b) (conjugate b)))
    (multiply (conjugate (multiply (conjugate b) (conjugate b))))
    (rotation-coordinate (multiply (conjugate b) (conjugate b))) (R.Xhalf z)
  ∙ cong (axial (conjugate b)) (read-X-actual z)

ratio : C → C → C
ratio = Hopf.Complex.longitude
picture : Jn.join C C → S.Susp C
picture = Hopf.Complex.picture

left-ratio : (a u v : C)
  → ratio (multiply a u) (multiply (conjugate a) v)
    ≡ multiply (conjugate (multiply a a)) (ratio u v)
left-ratio a u v = ratio-scaled a (conjugate a) u v
  ∙ cong (λ w → multiply w (ratio u v)) (sym (conjugate-product a a))

ratio-formula : (u v : C) → ratio u v ≡ multiply v (conjugate u)
ratio-formula u v = isoFunInjective (equivToIso (Hopf.Complex.H.right u)) _ _
  (secEq (Hopf.Complex.H.right u) v
    ∙ sym (associate v (conjugate u) u
      ∙ cong (multiply v) (conjugate-inverse u) ∙ unit-right v))

ratio-opposite : (u v : C) → ratio v u ≡ conjugate (ratio u v)
ratio-opposite u v = ratio-formula v u
  ∙ sym (cong conjugate (ratio-formula u v)
    ∙ conjugate-product v (conjugate u)
    ∙ cong (λ w → multiply w (conjugate v)) (Rotations.bar-involution u))

imaginary-ratio : (b u v : C)
  → ratio (multiply (negative v) (conjugate b)) (multiply u b)
    ≡ multiply (conjugate (multiply (conjugate b) (conjugate b))) (conjugate (ratio u v))
imaginary-ratio b u v = cong₂ ratio
    (cong (λ w → multiply w (conjugate b)) (negative-identity v) ∙ commute v (conjugate b))
    (commute u b ∙ cong (λ w → multiply w u) (sym (Rotations.bar-involution b)))
  ∙ left-ratio (conjugate b) v u
  ∙ cong (multiply (conjugate (multiply (conjugate b) (conjugate b)))) (ratio-opposite u v)

cd-real : (c : C) (x : Jn.join C C)
  → picture (Original.quaternionic-multiply (Jn.inl c) x) ≡ axial c (picture x)
cd-real c (Jn.inl u) = refl
cd-real c (Jn.inr v) = refl
cd-real c (Jn.push u v i) j = S.merid (left-ratio c u v j) i

cd-imaginary : (b : C) (x : Jn.join C C)
  → picture (Original.quaternionic-multiply (Jn.inr b) x) ≡ axial (conjugate b) (reflected (picture x))
cd-imaginary b (Jn.inl u) = refl
cd-imaginary b (Jn.inr v) = refl
cd-imaginary b (Jn.push u v i) j = S.merid (imaginary-ratio b u v j) (~ i)
