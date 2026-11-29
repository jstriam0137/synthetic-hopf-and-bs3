{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PairReflectionComposition where

-- A common cubical contraction face compares the complete literal
-- all-reflexive naturality and pasted cubes.  Every generated term is
-- checked by the ordinary safe Cubical kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair
import SyntheticGeometry.BS3.Selected.PairReflectionPasting as Paste
import SyntheticGeometry.BS3.Selected.PairReflectionDirectRadial as Left
import SyntheticGeometry.BS3.Selected.PairReflectionPastedRadial as Right

module Unit {ℓX ℓY ℓZ} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) (x : X) where

  module P = Paste.Diagram f g (refl {x = x}) refl
  pasted = P.pasted-with (Pair.unit f x) (Pair.unit g (f x))

  left : I → I → I → I → Z
  left = Left.Unit.radial f g x

  right : I → I → I → I → Z
  right = Right.Unit.radial f g x

  comparison : Pair.unit (g ∘ f) x ≡ pasted
  comparison h i j k = hcomp
    (λ r → λ { (h = i0) → left r i j k
               ; (h = i1) → right r i j k
               ; (i = i0) → left r i0 j k
               ; (i = i1) → left r i1 j k
               ; (j = i0) → left r i i0 k
               ; (j = i1) → left r i i1 k
               ; (k = i0) → g (f x)
               ; (k = i1) → g (f x) }) (g (f x))

  original : Paste.Composition f g (refl {x = x}) refl
  original = Pair.unit-beta (g ∘ f) x ∙ comparison
    ∙ sym (λ h → P.pasted-with (Pair.unit-beta f x h) (Pair.unit-beta g (f x) h))

composition : ∀ {ℓX ℓY ℓZ} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {x y t : X} (p : x ≡ t) (q : y ≡ t)
  → Paste.Composition f g p q
composition {X = X} f g {x = x} p q = J
  (λ t p → {y : X} (q : y ≡ t) → Paste.Composition f g p q)
  (λ q → J (λ y r → Paste.Composition f g refl (sym r)) (Unit.original f g x) (sym q)) p q
