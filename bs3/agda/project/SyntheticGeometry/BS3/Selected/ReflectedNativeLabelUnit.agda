{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ReflectedNativeLabelUnit where

-- Exact all-point label coherence used by the reflected native tail.
-- The original label proof and both original unit fillers remain literal.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import SyntheticGeometry.BS3.Selected.PointSaturationFunctor

module Unit {ℓQ ℓT} {Q : Type ℓQ} {T : Type ℓT} (read : Q → T) (v : Q) where
  eta : read v ≡ read v
  eta = refl ∙ refl
  label : cong read (refl ∙ refl) ∙ refl ∙ refl ≡ eta ∙ refl
  label = cong (λ p → p ∙ refl ∙ refl)
      (congFunct read (refl {x = v}) refl ∙ sym (rUnit refl))
    ∙ assoc refl refl refl
  mapped : refl {x = read v} ≡ cong read (refl ∙ refl)
  mapped = cong (cong read) (rUnit (refl {x = v}))
  word : eta ≡ eta ∙ refl
  word = lUnit eta ∙ cong (_∙ eta) mapped ∙ label

  left : I → I → I → T
  left r i j = saturatePointValue v (read v) (read v) r (word i j)
  right : I → I → I → T
  right r i j = saturatePointValue v (read v) (read v) r (rUnit eta i j)

  comparison : word ≡ rUnit eta
  comparison h i j = hcomp
    (λ r → λ { (h = i0) → left r i j
               ; (h = i1) → right r i j
               ; (i = i0) → left r i0 j
               ; (i = i1) → left r i1 j
               ; (j = i0) → read v
               ; (j = i1) → read v }) (read v)
