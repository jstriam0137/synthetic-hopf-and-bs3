{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.MapLeftUnitCoherence where

-- The left-unit counterpart of the exact map right-unit coherence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import SyntheticGeometry.BS3.Selected.PointSaturationFunctor

private variable ℓX ℓY : Level

Left : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {x y : X} (p : x ≡ y) → Type ℓY
Left f p = cong (cong f) (lUnit p) ∙ congFunct f refl p
  ≡ lUnit (cong f p)

module Unit {X : Type ℓX} {Y : Type ℓY} (f : X → Y) (x : X) where
  first = cong (cong f) (lUnit (refl {x = x})) ∙ congFunct f refl refl
  last = lUnit (refl {x = f x})

  left : I → I → I → Y
  left r i j = saturatePointValue x (f x) (f x) r (first i j)
  right : I → I → I → Y
  right r i j = saturatePointValue x (f x) (f x) r (last i j)

  comparison : Left f (refl {x = x})
  comparison h i j = hcomp
    (λ r → λ { (h = i0) → left r i j
               ; (h = i1) → right r i j
               ; (i = i0) → left r i0 j
               ; (i = i1) → left r i1 j
               ; (j = i0) → f x
               ; (j = i1) → f x }) (f x)

left-unit : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {x y : X} (p : x ≡ y) → Left f p
left-unit f {x = x} p = J (λ y p → Left f p) (Unit.comparison f x) p
