{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.EulerCircleCoordinates where

-- Literal Euler circle coordinate, including its positive generator and
-- the unit-corner calibration of the rotation formula.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Homotopy.WedgeConnectivity
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as S
import Cubical.HITs.S1 as S1
open import SyntheticGeometry.BS3.ProjectivePlane using (two-point-origin)
open import SyntheticGeometry.BS3.Polar.Base using (polar-swap)
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Selected.JoinSuspensionCoordinate as Coordinate
import SyntheticGeometry.BS3.Selected.ProjectiveSquare as Square
import SyntheticGeometry.BS3.Selected.ProjectiveCircleAction as Action
import SyntheticGeometry.BS3.Selected.ProjectiveReflection as Reflection
import SyntheticGeometry.BS3.Selected.ProjectiveRotations as Rotations

Q = Jn.join Bool Bool
real-coordinate : Iso Bool Real
Iso.fun real-coordinate true = S.north
Iso.fun real-coordinate false = S.south
Iso.inv real-coordinate S.north = true
Iso.inv real-coordinate S.south = false
Iso.sec real-coordinate S.north = refl
Iso.sec real-coordinate S.south = refl
Iso.ret real-coordinate true = refl
Iso.ret real-coordinate false = refl

read : Q → C
read = S.suspFun (Iso.fun real-coordinate) ∘ Coordinate.Coordinate.collapse Bool
read-equivalence : Q ≃ C
read-equivalence = compEquiv (Coordinate.Coordinate.equivalence Bool)
  (isoToEquiv (S.congSuspIso real-coordinate))

module R = Action.Construction two-point-origin using (rotate; sweep)
origin : C → C
origin c = read (R.rotate c (Jn.inl true))

private
  directed-generator : (Bool → Bool) → C-point ≡ C-point
  directed-generator f = cong read (sym (Square.Paths.left f true true))
    ∙ cong read (Square.Paths.left f false true)
  literal-generator : directed-generator not ≡ sym generator
  literal-generator = cong₂ _∙_
      (cong sym (congFunct read (Jn.push false false) (sym (Jn.push true false)))
        ∙ cong sym (sym (lUnit (sym (S.merid S.south)))))
      (congFunct read (Jn.push false true) (sym (Jn.push true true))
        ∙ sym (lUnit (sym (S.merid S.north))))
    ∙ sym (symDistr (S.merid S.north) (sym (S.merid S.south)))

origin-generator : cong origin generator ≡ sym generator
origin-generator = congFunct origin (S.merid S.north) (sym (S.merid S.south))
  ∙ cong directed-generator (funExt (Two.flip-bool (two-point-origin .snd)))
  ∙ literal-generator

private
  generator-square : cong (origin ∘ decode) S1.loop ≡ cong (conjugate ∘ decode) S1.loop
  generator-square = cong (cong origin) inverse-generator-calibration
    ∙ origin-generator ∙ sym conjugate-generator
    ∙ cong (cong conjugate) (sym inverse-generator-calibration)
  circle-law : (x : S1.S¹) → origin (decode x) ≡ conjugate (decode x)
  circle-law S1.base = refl
  circle-law (S1.loop i) j = compPath→Square
    (sym (rUnit _) ∙ generator-square ∙ lUnit _) i j
  retraction-base : Iso.ret circle-iso C-point ≡ refl
  retraction-base = sym (rUnit refl)

orbit-origin : (c : C) → origin c ≡ conjugate c
orbit-origin c = sym (cong origin (Iso.ret circle-iso c))
  ∙ circle-law (encode c) ∙ cong conjugate (Iso.ret circle-iso c)

orbit-origin-base : orbit-origin C-point ≡ refl
orbit-origin-base = cong (λ p → sym (cong origin p) ∙ refl ∙ cong conjugate p) retraction-base
  ∙ sym (lUnit (refl ∙ refl)) ∙ sym (lUnit refl)

private
  right : (c : C) → read (R.rotate c (Jn.inl true)) ≡ multiply (conjugate c) (read (Jn.inl true))
  right c = orbit-origin c ∙ sym (unit-right (conjugate c))
  left : (z : Q) → read (R.rotate C-point z) ≡ multiply (conjugate C-point) (read z)
  left z = sym (unit-left (read z))
  corner : right C-point ≡ left (Jn.inl true)
  corner = cong (_∙ sym (unit-right C-point)) orbit-origin-base
    ∙ sym (lUnit (sym (unit-right C-point)))
    ∙ cong sym (sym (lUnit (unit-left C-point)))
  module W = WedgeConnectivity 1 1 (C , C-point) C-connected
    (Q , Jn.inl true) (Reflection.square-connected two-point-origin)
    (λ c z → (read (R.rotate c z) ≡ multiply (conjugate c) (read z)) , C-groupoid _ _)
    right left corner using (extension; left; right; hom)

rotation-coordinate : (c : C) (z : Q) → read (R.rotate c z) ≡ multiply (conjugate c) (read z)
rotation-coordinate = W.extension

flip-read : (z : Q) → read (Jn.join→ not (λ b → b) z) ≡ conjugate (read z)
flip-read z = cong (S.suspFun (Iso.fun real-coordinate)) (Coordinate.Coordinate.flip Bool z)
  ∙ Coordinate.inversion-natural (Iso.fun real-coordinate) (Coordinate.Coordinate.collapse Bool z)
  ∙ cong S.invSusp (sym (Rotations.bar-involution (read z)))
  ∙ negative-identity (conjugate (read z))
