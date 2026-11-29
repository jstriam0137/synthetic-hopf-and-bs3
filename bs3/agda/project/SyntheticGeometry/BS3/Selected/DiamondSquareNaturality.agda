{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.DiamondSquareNaturality where

-- Compare the original path-composition image of a diamond with the
-- literal image of its whole square.  The proof contracts the complete
-- variable square, never its fixed-boundary filler space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R

private variable ℓ ℓ′ : Level

path-roundtrip : {X : Type ℓ} {a b c d : X}
  {p : a ≡ b} {q : c ≡ d} {r : a ≡ c} {s : b ≡ d}
  (h : p ∙ s ≡ r ∙ q) → Square→compPath (compPath→Square h) ≡ h
path-roundtrip {p = p} {q} {r} {s} h k i j =
  hcomp-equivFiller (compPath→Square-faces p q r s j i) (inS (h i j)) (~ k)

square-unit : {X : Type ℓ} (x : X) → compPath→Square (refl {x = refl {x = x} ∙ refl}) ≡ refl
square-unit x = cong compPath→Square (sym (Square→compPathΩ² refl)) ∙ R.square-roundtrip refl

record SquareData (X : Type ℓ) : Type ℓ where
  field
    nw ne sw se : X
    top : nw ≡ ne
    bottom : sw ≡ se
    left : nw ≡ sw
    right : ne ≡ se
    cell : Square left right top bottom
open SquareData

module Mapping {X : Type ℓ} {Y : Type ℓ′} (f : X → Y) where
  image : {a b c d : X} {p : a ≡ b} {q : c ≡ d} {r : a ≡ c} {s : b ≡ d}
    → p ∙ s ≡ r ∙ q → cong f p ∙ cong f s ≡ cong f r ∙ cong f q
  image {p = p} {q} {r} {s} h = sym (cong-∙ f p s)
    ∙ cong (cong f) h ∙ cong-∙ f r q

  property : SquareData X → Type ℓ′
  property z = compPath→Square (image (Square→compPath (cell z)))
    ≡ (λ i j → f (cell z i j))

  constant : (x : X) → SquareData X
  constant x .nw = x
  constant x .ne = x
  constant x .sw = x
  constant x .se = x
  constant x .top = refl
  constant x .bottom = refl
  constant x .left = refl
  constant x .right = refl
  constant x .cell = refl

  at-constant : (x : X) → property (constant x)
  at-constant x = cong compPath→Square
    (cong image (Square→compPathΩ² refl)
      ∙ cong (sym v ∙_) (sym (lUnit v)) ∙ lCancel v)
    ∙ square-unit (f x)
    where
    v = cong-∙ f (refl {x = x}) refl

  shrink : (z : SquareData X) → constant (nw z) ≡ z
  shrink z t .nw = nw z
  shrink z t .ne = top z t
  shrink z t .sw = left z t
  shrink z t .se = cell z t t
  shrink z t .top i = cell z (t ∧ i) i0
  shrink z t .bottom i = cell z (t ∧ i) t
  shrink z t .left j = cell z i0 (t ∧ j)
  shrink z t .right j = cell z t (t ∧ j)
  shrink z t .cell i j = cell z (t ∧ i) (t ∧ j)

  square : (z : SquareData X) → property z
  square z = subst property (shrink z) (at-constant (nw z))

  natural : {a b c d : X} {p : a ≡ b} {q : c ≡ d} {r : a ≡ c} {s : b ≡ d}
    (h : p ∙ s ≡ r ∙ q)
    → compPath→Square (image h) ≡ (λ i j → f (compPath→Square h i j))
  natural {a} {b} {c} {d} {p} {q} {r} {s} h =
    cong (compPath→Square ∘ image) (sym (path-roundtrip h)) ∙ square z
    where
    z : SquareData X
    z .nw = a
    z .ne = b
    z .sw = c
    z .se = d
    z .top = p
    z .bottom = q
    z .left = r
    z .right = s
    z .cell = compPath→Square h
