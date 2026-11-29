{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.EulerWeightedEdge where

-- The literal Euler join transition at an outer pole is the specified
-- transverse sweep followed by the selected axial rotation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import Cubical.HITs.Join as Jn
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.ProjectiveRotations as Rotations

private
  units : ∀ {ℓ} {A : Type ℓ} {x y : A} (p : x ≡ y)
    → refl ∙ refl ∙ p ∙ refl ∙ refl ≡ p
  units p = sym (lUnit (refl ∙ p ∙ refl ∙ refl))
    ∙ sym (lUnit (p ∙ refl ∙ refl))
    ∙ cong (p ∙_) (sym (lUnit refl)) ∙ sym (rUnit p)

module Construction (T : TwoPointSets) where
  module R = Rotations.Construction T using (euler; Zturn; Xsweep)

  weighted-edge : (a b : C) (i : T .fst)
    → cong (λ u → R.euler u (Jn.inl i)) (Jn.push a b)
      ≡ cong (R.Zturn (multiply a (conjugate b))) (sym (R.Xsweep (Jn.inl i)))
  weighted-edge a b i = cong
      (λ p → refl ∙ refl ∙ p ∙ refl ∙ refl)
      (cong (cong (R.Zturn (multiply a (conjugate b))))
        (sym (rUnit (sym (R.Xsweep (Jn.inl i))))))
    ∙ units (cong (R.Zturn (multiply a (conjugate b))) (sym (R.Xsweep (Jn.inl i))))
