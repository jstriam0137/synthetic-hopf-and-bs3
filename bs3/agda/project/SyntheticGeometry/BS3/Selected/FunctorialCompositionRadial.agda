{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.FunctorialCompositionRadial where

-- Retain the complete all-point Composite data.  Its second field is
-- already the exact radial filler of the first edge.  Only the two
-- outer ordinary path operations need an additional contraction face.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as F

module Unit {ℓX ℓY ℓZ} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) (x : X) where
  K = F.Composite (refl {x = g (f x)}) refl
  initial middle final : K
  initial = F.map (g ∘ f) (F.canonical (refl {x = x}) refl)
  middle = F.map g (F.canonical (refl {x = f x}) refl)
  final = F.canonical (refl {x = g (f x)}) refl
  first : initial ≡ middle
  first = cong (F.map g) (F.functor f (refl {x = x}) refl)
  second : middle ≡ final
  second = F.functor g (refl {x = f x}) refl
  direct : initial ≡ final
  direct = F.functor (g ∘ f) (refl {x = x}) refl
  complete : direct ≡ first ∙ second
  complete = isContr→isProp
    (isContr→isContrPath (F.contractible (refl {x = g (f x)}) refl) _ _)
    direct (first ∙ second)

  point : K → I → I → Z
  point u r j = u .snd r j

  functor : I → I → I → I → Z
  functor r h i j = hcomp (λ k → λ
    { (i = i0) → point initial r j
    ; (i = i1) → point (second k) r j
    ; (h = i0) → point (compPath-filler first second k i) r j
    ; (j = i0) → g (f x)
    ; (j = i1) → g (f x)
    ; (r = i0) → g (f x)
    }) (point (first i) r j)

  radial : I → I → I → I → Z
  radial r h i j = hcomp (λ k → λ
    { (h = i0) → point (direct i) r j
    ; (h = i1) → functor r k i j
    ; (i = i0) → point initial r j
    ; (i = i1) → point final r j
    ; (j = i0) → g (f x)
    ; (j = i1) → g (f x)
    ; (r = i0) → g (f x)
    }) (point (complete h i) r j)

  one : (h i j : I) → radial i1 h i j ≡ F.composition f g (refl {x = x}) refl h i j
  one h i j = refl
  zero : (h i j : I) → radial i0 h i j ≡ g (f x)
  zero h i j = refl
