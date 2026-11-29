{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.EulerPolePaths where

-- Both signed Euler columns, including the original flip endpoint path.
-- Only equality of finite Boolean points is used in the calibration.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.ProjectivePlane using (two-point-origin)
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Selected.EulerCoordinates as E
import SyntheticGeometry.BS3.Selected.TransverseHemisphere as Transverse
import SyntheticGeometry.BS3.Selected.EulerWeightedEdge as Edge
import SyntheticGeometry.BS3.Selected.ProjectiveRotations as Rotations

module R = Rotations.Construction two-point-origin using (euler; Zturn; Xsweep; flip; module A)
module T = Transverse.Construction two-point-origin using (via; selected-pole)
module W = Edge.Construction two-point-origin using (weighted-edge)

pole : Bool → S.Susp C
pole i = E.read2 (Jn.inl i)
flip-reading : (i : Bool) → R.flip i ≡ not i
flip-reading = Two.flip-bool (two-point-origin .snd)
meridian : (i : Bool) (c : C) → pole i ≡ pole (not i)
meridian true c = S.merid c
meridian false c = sym (S.merid c)

private
  base-reading : (f : E.Q → E.Q) (i : Bool)
    → cong E.read2 (cong (Jn.join→ (λ b → b) f)
        (sym (Jn.push (not i) (Jn.inl i) ∙ sym (Jn.push i (Jn.inl i))))) ∙ refl
      ≡ meridian i (E.read (f (Jn.inl i)))
  base-reading f true = cong (_∙ refl)
      (cong sym (congFunct (λ z → E.read2 (Jn.join→ (λ b → b) f z))
        (Jn.push false (Jn.inl true)) (sym (Jn.push true (Jn.inl true))))
        ∙ cong sym (sym (lUnit (sym (S.merid (E.read (f (Jn.inl true))))))))
    ∙ sym (rUnit (S.merid (E.read (f (Jn.inl true)))))
  base-reading f false = cong (_∙ refl)
      (cong sym (congFunct (λ z → E.read2 (Jn.join→ (λ b → b) f z))
        (Jn.push true (Jn.inl false)) (sym (Jn.push false (Jn.inl false))))
        ∙ cong sym (sym (rUnit (S.merid (E.read (f (Jn.inl false)))))))
    ∙ sym (rUnit (sym (S.merid (E.read (f (Jn.inl false))))))

at-axis : (f : E.Q → E.Q) (i j : Bool) (e : j ≡ not i)
  → cong E.read2 (cong (Jn.join→ (λ b → b) f)
      (sym (Jn.push j (Jn.inl i) ∙ sym (Jn.push i (Jn.inl i))))) ∙ cong pole e
    ≡ meridian i (E.read (f (Jn.inl i)))
at-axis f i j e = J
  (λ k p → cong E.read2 (cong (Jn.join→ (λ b → b) f)
      (sym (Jn.push k (Jn.inl i) ∙ sym (Jn.push i (Jn.inl i))))) ∙ cong pole (sym p)
    ≡ meridian i (E.read (f (Jn.inl i))))
  (base-reading f i) (sym e)

selected-forward : cong E.read2 (sym (R.Xsweep (Jn.inl true)))
    ∙ cong pole (flip-reading true) ≡ S.merid C-point
selected-forward = cong (λ p → cong E.read2 (sym p) ∙ cong pole (flip-reading true))
    (T.selected-pole true)
  ∙ J (λ k p → cong E.read2
        (sym (Jn.push k (Jn.inl true) ∙ sym (Jn.push true (Jn.inl true))))
          ∙ cong pole (sym p) ≡ S.merid C-point)
      direct-base
      (sym (flip-reading true))
  where
  direct-base : cong E.read2
      (sym (Jn.push false (Jn.inl true) ∙ sym (Jn.push true (Jn.inl true)))) ∙ refl
      ≡ S.merid C-point
  direct-base = cong (_∙ refl)
      (cong sym (congFunct E.read2 (Jn.push false (Jn.inl true))
        (sym (Jn.push true (Jn.inl true))))
      ∙ cong sym (sym (lUnit (sym (S.merid C-point)))))
    ∙ sym (rUnit (S.merid C-point))

marked-edge : (a b : C) (i : Bool)
  → cong (λ u → E.read2 (R.euler u (Jn.inl i))) (Jn.push a b)
      ∙ cong pole (flip-reading i)
    ≡ meridian i (multiply (conjugate (multiply a (conjugate b))) (E.read (Jn.inl i)))
marked-edge a b i = cong (_∙ cong pole (flip-reading i))
    (cong (cong E.read2) (W.weighted-edge a b i)
      ∙ cong (λ p → cong E.read2 (cong (R.Zturn (multiply a (conjugate b))) (sym p)))
        (T.selected-pole i))
  ∙ at-axis (R.A.rotate (multiply a (conjugate b))) i (R.flip i) (flip-reading i)
  ∙ cong (meridian i) (E.rotation-coordinate (multiply a (conjugate b)) (Jn.inl i))
