{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PairReflectionPasting where

-- The exact pasted arbitrary-map reflection naturality diagram.
-- Comparison with the direct composite-map witness is a higher face;
-- this file specifies the pasted path without assuming that face.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as Functor

private variable ℓX ℓY ℓZ : Level

module Diagram {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {x y t : X} (p : x ≡ t) (q : y ≡ t) where

  a = cong (cong f) (Pair.turn p q)
  b = O.pair-map f p q
  c = cong sym (O.pair-map f q p)
  d = Pair.turn (cong f p) (cong f q)
  bg = O.pair-map g (cong f p) (cong f q)
  cg = cong sym (O.pair-map g (cong f q) (cong f p))
  dg = Pair.turn (cong (g ∘ f) p) (cong (g ∘ f) q)

  outgoing : O.pair-map (g ∘ f) p q ≡ cong (cong g) b ∙ bg
  outgoing = Functor.composition f g p (sym q)

  incoming : cong sym (O.pair-map (g ∘ f) q p) ≡ cong (cong g) c ∙ cg
  incoming = cong (cong sym) (Functor.composition f g q (sym p))
    ∙ congFunct sym (cong (cong g) (O.pair-map f q p))
      (O.pair-map g (cong f q) (cong f p))

  mapped-with : a ∙ b ≡ c ∙ d → cong (cong g) a ∙ cong (cong g) b
    ≡ cong (cong g) c ∙ cong (cong g) d
  mapped-with h = sym (congFunct (cong g) a b)
    ∙ cong (cong (cong g)) h
    ∙ congFunct (cong g) c d

  mapped-naturality : cong (cong g) a ∙ cong (cong g) b
    ≡ cong (cong g) c ∙ cong (cong g) d
  mapped-naturality = mapped-with (Pair.natural f p q)

  pasted-with : a ∙ b ≡ c ∙ d
    → cong (cong g) d ∙ bg ≡ cg ∙ dg
    → cong (cong (g ∘ f)) (Pair.turn p q) ∙ O.pair-map (g ∘ f) p q
    ≡ cong sym (O.pair-map (g ∘ f) q p) ∙ dg
  pasted-with h k = cong (cong (cong g) a ∙_) outgoing
    ∙ assoc (cong (cong g) a) (cong (cong g) b) bg
    ∙ cong (_∙ bg) (mapped-with h)
    ∙ sym (assoc (cong (cong g) c) (cong (cong g) d) bg)
    ∙ cong (cong (cong g) c ∙_) k
    ∙ assoc (cong (cong g) c) cg dg
    ∙ cong (_∙ dg) (sym incoming)

  pasted : cong (cong (g ∘ f)) (Pair.turn p q) ∙ O.pair-map (g ∘ f) p q
    ≡ cong sym (O.pair-map (g ∘ f) q p) ∙ dg
  pasted = pasted-with (Pair.natural f p q) (Pair.natural g (cong f p) (cong f q))

pasted : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {x y t : X} (p : x ≡ t) (q : y ≡ t)
  → cong (cong (g ∘ f)) (Pair.turn p q) ∙ O.pair-map (g ∘ f) p q
    ≡ cong sym (O.pair-map (g ∘ f) q p)
      ∙ Pair.turn (cong (g ∘ f) p) (cong (g ∘ f) q)
pasted f g p q = Diagram.pasted f g p q

Composition : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {x y t : X} (p : x ≡ t) (q : y ≡ t)
  → Type ℓZ
Composition f g p q = Pair.natural (g ∘ f) p q ≡ pasted f g p q
