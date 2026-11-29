{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.MapUnitCoherence where

-- Exact preservation of the retained Cubical right-unit witness.
-- The unit case is an explicit cubical filler; ordinary path induction
-- gives the result for every source path, with no fixed-fibre truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import SyntheticGeometry.BS3.Selected.PointSaturationFunctor

private variable ℓX ℓY : Level

Right : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {x y : X} (p : x ≡ y) → Type ℓY
Right f p = cong (cong f) (rUnit p) ∙ congFunct f p refl
  ≡ rUnit (cong f p)

module Unit {X : Type ℓX} {Y : Type ℓY} (f : X → Y) (x : X) where
  first = cong (cong f) (rUnit (refl {x = x})) ∙ congFunct f refl refl
  last = rUnit (refl {x = f x})

  left : I → I → I → Y
  left r i j = saturatePointValue x (f x) (f x) r (first i j)
  right : I → I → I → Y
  right r i j = saturatePointValue x (f x) (f x) r (last i j)

  comparison : Right f (refl {x = x})
  comparison h i j = hcomp
    (λ r → λ { (h = i0) → left r i j
               ; (h = i1) → right r i j
               ; (i = i0) → left r i0 j
               ; (i = i1) → left r i1 j
               ; (j = i0) → f x
               ; (j = i1) → f x }) (f x)

right-unit : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {x y : X} (p : x ≡ y) → Right f p
right-unit f {x = x} p = J (λ y p → Right f p) (Unit.comparison f x) p
