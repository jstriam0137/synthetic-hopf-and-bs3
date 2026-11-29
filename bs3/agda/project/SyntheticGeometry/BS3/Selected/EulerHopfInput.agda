{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.EulerHopfInput where

-- The original Hopf longitude is fed into the actual Euler action.
-- Both input poles and the complete input meridian are specified.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Bool using (true; false)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle
open import SyntheticGeometry.BS3.Selected.EulerCoordinates public
  using (Q; Y; read; read2; read-equivalence; ratio; picture; axial; reflected)
import SyntheticGeometry.BS3.Selected.EulerCoordinates as E
import SyntheticGeometry.BS3.Selected.HopfStage as Original
import SyntheticGeometry.BS3.Selected.Join2 as Join2

arc : Q → J.inl true ≡ J.inl {B = Q} false
arc q = J.push true q ∙ sym (J.push false q)
longitude : C → Q
longitude = invEq read-equivalence
longitude-read : (c : C) → read (longitude c) ≡ c
longitude-read = secEq read-equivalence
arc-read : (q : Q) → cong read2 (arc q) ≡ S.merid (read q)
arc-read q = congFunct read2 (J.push true q) (sym (J.push false q))
  ∙ sym (rUnit (S.merid (read q)))

input : J.join C C → Y
input (J.inl c) = J.inl true
input (J.inr d) = J.inl false
input (J.push c d i) = arc (longitude (ratio c d)) i
input-edge : (c d : C) → cong input (J.push c d) ≡ arc (longitude (ratio c d))
input-edge c d = refl
input-read : (x : J.join C C) → read2 (input x) ≡ picture x
input-read (J.inl c) = refl
input-read (J.inr d) = refl
input-read (J.push c d i) j = compPath→Square
  (sym (rUnit _) ∙ arc-read (longitude (ratio c d))
    ∙ cong S.merid (longitude-read (ratio c d)) ∙ lUnit _) i j

action : J.join C C → J.join C C → S.Susp C
action a x = read2 (E.R.euler a (input x))

real-row : (c : C) (x : J.join C C) → action (J.inl c) x ≡ axial c (picture x)
real-row c x = E.euler-real c (input x) ∙ cong (axial c) (input-read x)
imaginary-row : (b : C) (x : J.join C C)
  → action (J.inr b) x ≡ axial (conjugate b) (reflected (picture x))
imaginary-row b x = E.euler-imaginary b (input x)
  ∙ cong (axial (conjugate b)) (cong reflected (input-read x))
real-product : (c : C) (x : J.join C C)
  → action (J.inl c) x ≡ picture (Original.quaternionic-multiply (J.inl c) x)
real-product c x = real-row c x ∙ sym (E.cd-real c x)
imaginary-product : (b : C) (x : J.join C C)
  → action (J.inr b) x ≡ picture (Original.quaternionic-multiply (J.inr b) x)
imaginary-product b x = imaginary-row b x ∙ sym (E.cd-imaginary b x)

actual-diagram : Join2.Data C C C C (S.Susp C)
actual-diagram = Join2.diagram action
actual-evaluates : (a x : J.join C C) → Join2.evaluate actual-diagram a x ≡ action a x
actual-evaluates = Join2.evaluates action
