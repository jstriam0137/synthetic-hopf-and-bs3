{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.MapAppendUnitCoherence where

-- Preserve the exact append/prepend-unit witnesses while the new loop
-- moves along a supplied path from reflexivity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.MapUnitCoherence as Right
import SyntheticGeometry.BS3.Selected.MapLeftUnitCoherence as Left

private variable ℓX ℓY : Level

right : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {x y : X} (p : x ≡ y) {q : y ≡ y} (a : refl ≡ q)
  → cong (cong f) (rUnit p ∙ cong (p ∙_) a) ∙ congFunct f p q
    ≡ rUnit (cong f p) ∙ cong (cong f p ∙_) (cong (cong f) a)
right f p {q} a =
  cong (_∙ congFunct f p q) (congFunct (cong f) (rUnit p) (cong (p ∙_) a))
  ∙ sym (assoc (cong (cong f) (rUnit p))
      (cong (cong f) (cong (p ∙_) a)) (congFunct f p q))
  ∙ cong (cong (cong f) (rUnit p) ∙_)
      (Square→compPath (λ t u → congFunct f p (a t) u))
  ∙ assoc (cong (cong f) (rUnit p)) (congFunct f p refl)
      (cong (cong f p ∙_) (cong (cong f) a))
  ∙ cong (_∙ cong (cong f p ∙_) (cong (cong f) a)) (Right.right-unit f p)

left : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {x y : X} (p : x ≡ y) {q : x ≡ x} (a : refl ≡ q)
  → cong (cong f) (lUnit p ∙ cong (_∙ p) a) ∙ congFunct f q p
    ≡ lUnit (cong f p) ∙ cong (_∙ cong f p) (cong (cong f) a)
left f p {q} a =
  cong (_∙ congFunct f q p) (congFunct (cong f) (lUnit p) (cong (_∙ p) a))
  ∙ sym (assoc (cong (cong f) (lUnit p))
      (cong (cong f) (cong (_∙ p) a)) (congFunct f q p))
  ∙ cong (cong (cong f) (lUnit p) ∙_)
      (Square→compPath (λ t u → congFunct f (a t) p u))
  ∙ assoc (cong (cong f) (lUnit p)) (congFunct f refl p)
      (cong (_∙ cong f p) (cong (cong f) a))
  ∙ cong (_∙ cong (_∙ cong f p) (cong (cong f) a)) (Left.left-unit f p)
