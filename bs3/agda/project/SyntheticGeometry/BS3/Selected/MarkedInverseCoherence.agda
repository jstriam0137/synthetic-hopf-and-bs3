{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.MarkedInverseCoherence where

-- The literal marked inverse and marked inverse-with-tail calculations
-- used by CarrierPoleImage and CarrierEndpointBindings. Naming them
-- separately exposes their exact higher-face obligations to clients.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.MapSymmetryCoherence as Symmetry
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as Functor

private variable ℓX ℓY ℓZ : Level

pole-composition : {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {x y z : X}
  (p : x ≡ y) (q : y ≡ z) {h : x ≡ z} (beta : h ≡ p ∙ q)
  → cong (cong g) (cong (cong f) beta ∙ congFunct f p q)
      ∙ congFunct g (cong f p) (cong f q)
    ≡ cong (cong (g ∘ f)) beta ∙ congFunct (g ∘ f) p q
pole-composition f g p q beta =
  cong (_∙ congFunct g (cong f p) (cong f q))
    (congFunct (cong g) (cong (cong f) beta) (congFunct f p q))
  ∙ sym (assoc (cong (cong (g ∘ f)) beta)
      (cong (cong g) (congFunct f p q)) (congFunct g (cong f p) (cong f q)))
  ∙ cong (cong (cong (g ∘ f)) beta ∙_) (sym (Functor.composition f g p q))

inverse : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {x y z : X} (p : x ≡ y) (q : y ≡ z) {h : x ≡ z} (u : h ≡ p ∙ q)
  → cong (cong f) (cong sym u ∙ symDistr p q) ∙ congFunct f (sym q) (sym p)
    ≡ cong sym (cong (cong f) u ∙ congFunct f p q)
        ∙ symDistr (cong f p) (cong f q)
inverse f p q u =
  cong (_∙ cn) (congFunct (cong f) (cong sym u) (symDistr p q))
  ∙ sym (assoc a s cn)
  ∙ cong (a ∙_) (Symmetry.natural f p q)
  ∙ assoc a cp d
  ∙ cong (_∙ d) (sym (congFunct sym (cong (cong f) u) (congFunct f p q)))
  where
  a = cong sym (cong (cong f) u)
  s = cong (cong f) (symDistr p q)
  cn = congFunct f (sym q) (sym p)
  cp = cong sym (congFunct f p q)
  d = symDistr (cong f p) (cong f q)

with-tail : {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
  {x y z : X} (p : x ≡ y) (q : y ≡ z) {h : x ≡ z} (u : h ≡ p ∙ q)
  {r : g z ≡ g x} (tail : sym (cong g q) ∙ sym (cong g p) ≡ r)
  → cong (cong g) (cong sym u ∙ symDistr p q)
      ∙ (congFunct g (sym q) (sym p) ∙ tail)
    ≡ cong sym (cong (cong g) u ∙ congFunct g p q)
      ∙ (symDistr (cong g p) (cong g q) ∙ tail)
with-tail g p q u tail =
  cong (_∙ (cn ∙ tail)) (congFunct (cong g) (cong sym u) (symDistr p q))
  ∙ sym (assoc a s (cn ∙ tail))
  ∙ cong (a ∙_) (assoc s cn tail)
  ∙ cong (λ v → a ∙ (v ∙ tail)) (Symmetry.natural g p q)
  ∙ cong (a ∙_) (sym (assoc cp d tail))
  ∙ assoc a cp (d ∙ tail)
  ∙ cong (_∙ (d ∙ tail)) (sym (congFunct sym (cong (cong g) u) (congFunct g p q)))
  where
  a = cong sym (cong (cong g) u)
  s = cong (cong g) (symDistr p q)
  cn = congFunct g (sym q) (sym p)
  cp = cong sym (congFunct g p q)
  d = symDistr (cong g p) (cong g q)

module Diagram {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {x y z : X}
  (p : x ≡ y) (q : y ≡ z) {h : x ≡ z} (beta : h ≡ p ∙ q) where

  source = cong sym beta ∙ symDistr p q
  first-pole = cong (cong f) beta ∙ congFunct f p q
  middle = cong sym first-pole ∙ symDistr (cong f p) (cong f q)
  final-pole = cong (cong (g ∘ f)) beta ∙ congFunct (g ∘ f) p q
  final = cong sym final-pole ∙ symDistr (cong (g ∘ f) p) (cong (g ∘ f) q)
  a = cong (cong f) source
  b = congFunct f (sym q) (sym p)
  bg = congFunct g (sym (cong f q)) (sym (cong f p))

  pasted : cong (cong (g ∘ f)) source ∙ congFunct (g ∘ f) (sym q) (sym p)
    ≡ final
  pasted = cong (cong (cong g) a ∙_) (Functor.composition f g (sym q) (sym p))
    ∙ assoc (cong (cong g) a) (cong (cong g) b) bg
    ∙ cong (_∙ bg) (sym (congFunct (cong g) a b)
      ∙ cong (cong (cong g)) (inverse f p q beta))
    ∙ inverse g (cong f p) (cong f q) first-pole
    ∙ cong (λ u → cong sym u ∙ symDistr (cong (g ∘ f) p) (cong (g ∘ f) q))
      (pole-composition f g p q beta)

  Composition : Type ℓZ
  Composition = inverse (g ∘ f) p q beta ≡ pasted
