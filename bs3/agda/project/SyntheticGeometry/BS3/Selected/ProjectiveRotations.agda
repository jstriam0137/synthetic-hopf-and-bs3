{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ProjectiveRotations where

-- Euler's original two axial rotations on the actual unordered triple
-- join, in the selected carrier variant specified by selected/sweep.patch.
-- The transverse sweep and transition retain their full path data.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function hiding (flip)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (false)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets; plane-family; Plane)
open import SyntheticGeometry.BS3.Polar.Base using (polar-swap)
open import SyntheticGeometry.BS3.Selected.Circle
open import SyntheticGeometry.BS3.Selected.BRPhaseProjection using (commute; interchange)
import SyntheticGeometry.BS3.Selected.ProjectiveCircleAction as Action
import SyntheticGeometry.BS3.Selected.ProjectiveReflection as Reflection
import SyntheticGeometry.BS3.Selected.JoinAssociatorNaturality as Assoc
import SyntheticGeometry.BS3.Selected.ProjectiveSweep as Selected

bar-involution : (c : C) → conjugate (conjugate c) ≡ c
bar-involution S.north = refl
bar-involution S.south = refl
bar-involution (S.merid a i) j = S.merid (S.invSusp² a j) i

phase-sum : (a b : C)
  → multiply (multiply a b) (multiply a (conjugate b)) ≡ multiply a a
phase-sum a b = interchange a b a (conjugate b)
  ∙ cong (multiply (multiply a a)) (commute b (conjugate b) ∙ conjugate-inverse b)
  ∙ unit-right (multiply a a)

phase-difference : (a b : C)
  → multiply (multiply a b) (conjugate (multiply a (conjugate b))) ≡ multiply b b
phase-difference a b = cong (multiply (multiply a b)) (conjugate-product a (conjugate b))
  ∙ cong (λ v → multiply (multiply a b) (multiply v (conjugate a))) (bar-involution b)
  ∙ cong (multiply (multiply a b)) (commute b (conjugate a))
  ∙ interchange a b (conjugate a) b
  ∙ cong (λ v → multiply v (multiply b b)) (commute a (conjugate a) ∙ conjugate-inverse a)
  ∙ unit-left (multiply b b)

private
  join-id : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (x : J.join A B)
    → J.join→ (λ v → v) (λ v → v) x ≡ x
  join-id (J.inl a) = refl
  join-id (J.inr b) = refl
  join-id (J.push a b i) = refl

-- Public alias for the retained identity-join path used in Xsweep.
-- Arbitrary-last-axis specializations use this exact same proof term.
join-identity : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (x : J.join A B)
  → J.join→ (λ v → v) (λ v → v) x ≡ x
join-identity = join-id

module Construction (T : TwoPointSets) where
  module A = Action.Construction T using (half; sweep; rotate; multiply-action)
  module R = Reflection.Construction T using (mirror; mirror-rotate)
  flip : T .fst → T .fst
  flip = polar-swap T .fst
  Sphere = plane-family T
  Zturn : C → Sphere → Sphere
  Zturn c = J.join→ (λ v → v) (A.rotate c)
  Xhalf : Sphere → Sphere
  Xhalf = J.join→ flip R.mirror

  Zmul : (a b : C) (x : Sphere)
    → Zturn (multiply a b) x ≡ Zturn a (Zturn b x)
  Zmul a b (J.inl v) = refl
  Zmul a b (J.inr q) = cong J.inr (A.multiply-action a b q)
  Zmul a b (J.push v q i) j = J.push v (A.multiply-action a b q j) i

  XZ : (a : C) (x : Sphere) → Xhalf (Zturn a x) ≡ Zturn (conjugate a) (Xhalf x)
  XZ a (J.inl v) = refl
  XZ a (J.inr q) = cong J.inr (R.mirror-rotate a q)
  XZ a (J.push v q i) j = J.push (flip v) (R.mirror-rotate a q j) i

  module N = Assoc.Maps flip flip (λ (v : T .fst) → v) using (back; natural)
  Xsweep : (x : Sphere) → Xhalf x ≡ x
  Xsweep = Selected.Motion.sweep (T .fst) flip (A.sweep false) (T .fst)

  edge : (a b : C) (x : Sphere)
    → Zturn (multiply a a) x ≡ Zturn (multiply b b) (Xhalf x)
  edge a b x = cong (λ c → Zturn c x) (sym (phase-sum a b))
    ∙ Zmul p s x
    ∙ cong (Zturn p) (sym (Xsweep (Zturn s x)) ∙ XZ s x)
    ∙ sym (Zmul p (conjugate s) (Xhalf x))
    ∙ cong (λ c → Zturn c (Xhalf x)) (phase-difference a b)
    where
    p = multiply a b
    s = multiply a (conjugate b)

  euler : J.join C C → Sphere → Sphere
  euler (J.inl a) x = Zturn (multiply a a) x
  euler (J.inr b) x = Zturn (multiply (conjugate b) (conjugate b)) (Xhalf x)
  euler (J.push a b i) x = edge a (conjugate b) x i

projective-euler : J.join C C → Plane → Plane
projective-euler a (T , z) = T , Construction.euler T a z
