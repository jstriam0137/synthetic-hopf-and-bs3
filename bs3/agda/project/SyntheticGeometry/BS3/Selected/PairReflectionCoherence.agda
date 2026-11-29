{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PairReflectionCoherence where

-- Naturality of the precise double-inverse pair normalization used by
-- the selected native longitude.  It is valid for arbitrary maps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.MapSymmetryCoherence as Symmetry
import SyntheticGeometry.BS3.Selected.SymmetryCoherence as Statement
import SyntheticGeometry.BS3.Selected.OuterColumns as O

private variable ℓ ℓ′ : Level

turn : {X : Type ℓ} {x y z : X} (p : x ≡ z) (q : y ≡ z)
  → sym (O.pair q p) ≡ O.pair p q
turn p q = cong sym (sym (symDistr p (sym q)))

private
  rotate : {X : Type ℓ} {x y z w : X}
    (a : x ≡ y) (b : y ≡ w) (c : x ≡ z) (d : z ≡ w)
    → a ∙ b ≡ c ∙ d → sym a ∙ c ≡ b ∙ sym d
  rotate a b c d h = cong (sym a ∙_) (sym (compPathr-cancel (sym d) c))
    ∙ cong (λ u → sym a ∙ (u ∙ sym d)) (sym h)
    ∙ assoc (sym a) (a ∙ b) (sym d)
    ∙ cong (_∙ sym d) (compPathl-cancel (sym a) b)

from-symmetry : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y)
  {x y z : X} (p : x ≡ z) (q : y ≡ z)
  → Statement.Statement f p (sym q)
  → cong (cong f) (turn p q) ∙ O.pair-map f p q
    ≡ cong sym (O.pair-map f q p) ∙ turn (cong f p) (cong f q)
from-symmetry f p q h = sym (congFunct sym (sym a) c)
  ∙ cong (cong sym) (rotate a b c d h)
  ∙ congFunct sym b (sym d)
  where
  a = cong (cong f) (symDistr p (sym q))
  b = O.pair-map f q p
  c = cong sym (O.pair-map f p q)
  d = symDistr (cong f p) (sym (cong f q))

natural : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y)
  {x y z : X} (p : x ≡ z) (q : y ≡ z)
  → cong (cong f) (turn p q) ∙ O.pair-map f p q
    ≡ cong sym (O.pair-map f q p) ∙ turn (cong f p) (cong f q)
natural f p q = from-symmetry f p q (Symmetry.natural f p (sym q))

unit : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y) (x : X)
  → cong (cong f) (turn (refl {x = x}) refl) ∙ O.pair-map f refl refl
    ≡ cong sym (O.pair-map f refl refl) ∙ turn (refl {x = f x}) refl
unit f x = from-symmetry f refl refl (Symmetry.unit f x)

unit-beta : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y) (x : X)
  → natural f (refl {x = x}) refl ≡ unit f x
unit-beta f x = cong (from-symmetry f refl refl) (Symmetry.unit-beta f x)
