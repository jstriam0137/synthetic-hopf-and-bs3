{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.EulerActionLongitudes where

-- All four labels of the actual Euler action, expressed in the same
-- outer weight and inner longitude used by the original BR diagram.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle
open import SyntheticGeometry.BS3.Selected.BRPhaseProjection using (commute)
import SyntheticGeometry.BS3.Selected.EulerCoordinates as E
import SyntheticGeometry.BS3.Selected.EulerHopfInput as I
import SyntheticGeometry.BS3.Selected.EulerPolePaths as P
import SyntheticGeometry.BS3.Selected.ProjectiveRotations as R
import SyntheticGeometry.BS3.Selected.EulerActionDiagram as A
open import SyntheticGeometry.BS3.Selected.ProjectedDiamond using (AC; BD; BC; AD)

outer : C → C → C
outer a b = multiply a (conjugate b)
inner : C → C → C
inner = multiply
weight : C → C → C → C
weight a b = multiply (conjugate (outer a b))
index : C → C → C → C → C
index a b c d = multiply (conjugate (inner a b)) (I.ratio c d)

conjugate-to-inversion : (x : C) → conjugate x ≡ S.invSusp x
conjugate-to-inversion x = sym
  (cong S.invSusp (sym (R.bar-involution x)) ∙ negative-identity (conjugate x))

real : (a b c d : C) → A.labels (BC , a , c , d) ≡ weight a b (index a b c d)
real a b c d = E.rotation-coordinate (multiply a a) (I.longitude (I.ratio c d))
  ∙ cong (multiply (conjugate (multiply a a))) (I.longitude-read (I.ratio c d))
  ∙ cong (λ x → multiply (conjugate x) (I.ratio c d)) (sym (R.phase-sum a b))
  ∙ cong (λ x → multiply x (I.ratio c d)) (conjugate-product (inner a b) (outer a b))
  ∙ associate (conjugate (outer a b)) (conjugate (inner a b)) (I.ratio c d)

imaginary : (a b c d : C) → A.labels (AD , b , c , d)
  ≡ weight a b (S.invSusp (index a b c d))
imaginary a b c d = E.rotation-coordinate (multiply (conjugate b) (conjugate b))
    (Jn.join→ P.R.flip (λ v → v) v)
  ∙ cong (multiply (conjugate (multiply (conjugate b) (conjugate b))))
      (cong (λ f → I.read (Jn.join→ f (λ x → x) v)) (funExt P.flip-reading)
        ∙ E.flip-read v ∙ cong conjugate (I.longitude-read r))
  ∙ cong (λ z → multiply z (conjugate r))
      (conjugate-product (conjugate b) (conjugate b)
        ∙ cong₂ multiply (R.bar-involution b) (R.bar-involution b)
        ∙ sym (R.phase-difference a b)
        ∙ commute (inner a b) (conjugate (outer a b)))
  ∙ associate (conjugate (outer a b)) (inner a b) (conjugate r)
  ∙ cong (weight a b)
      (commute (inner a b) (conjugate r)
        ∙ sym (conjugate-product (conjugate (inner a b)) r
          ∙ cong (multiply (conjugate r)) (R.bar-involution (inner a b)))
        ∙ conjugate-to-inversion (index a b c d))
  where
  r = I.ratio c d
  v = I.longitude r

angles : (a b c d : C) → A.L.angles A.labels a b c d
  ≡ ((weight a b S.north , weight a b S.south) ,
     (weight a b (index a b c d) , weight a b (S.invSusp (index a b c d))))
angles a b c d t = ((weight a b S.north , weight a b S.south) ,
  (real a b c d t , imaginary a b c d t))
