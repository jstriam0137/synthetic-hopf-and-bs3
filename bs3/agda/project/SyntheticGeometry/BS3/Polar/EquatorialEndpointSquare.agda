{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.EquatorialEndpointSquare where

-- Typed pasting of an actual vertex square with its finite endpoint
-- correction.  All source paths and target tails remain explicit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Polar.EndpointCalibration as C

private
  variable ℓ ℓ' : Level
           X : Type ℓ
           Y : Type ℓ'

natural : (f g : X → Y) (h : (x : X) → f x ≡ g x) {x y : X} (p : x ≡ y)
  → cong f p ∙ h y ≡ h x ∙ cong g p
natural f g h p = Square→compPath (λ i j → h (p i) j)

map-square : (f : X → Y) {a b c d : X}
  (p : a ≡ b) (q : b ≡ d) (r : a ≡ c) (s : c ≡ d)
  → p ∙ q ≡ r ∙ s → cong f p ∙ cong f q ≡ cong f r ∙ cong f s
map-square f p q r s h = sym (congFunct f p q)
  ∙ cong (cong f) h ∙ congFunct f r s

paste : (f : X → Y) (post : Y → Y) {u v w : X} {b z₀ z₁ z₂ : Y}
  (m : u ≡ w) (p : u ≡ v) (q : v ≡ w)
  (alpha : b ≡ z₀) (beta-flip : f v ≡ z₁) (beta : f w ≡ z₂)
  (twist : f u ≡ post b) (d₀ : post z₀ ≡ z₁) (d₁ : z₁ ≡ z₂) (d : post z₀ ≡ z₂)
  → p ∙ q ≡ m
  → cong f p ∙ beta-flip ≡ twist ∙ (cong post alpha ∙ d₀)
  → cong f q ∙ beta ≡ beta-flip ∙ d₁
  → d₀ ∙ d₁ ≡ d
  → cong f m ∙ beta ≡ twist ∙ (cong post alpha ∙ d)
paste f post m p q alpha beta-flip beta twist d₀ d₁ d moved first last tails =
  cong (_∙ beta) (cong (cong f) (sym moved))
  ∙ cong (_∙ beta) (congFunct f p q)
  ∙ C.paste (cong f p) (cong f q) beta-flip beta twist
      (cong post alpha ∙ d₀) d₁ first last
  ∙ cong (twist ∙_) (sym (assoc (cong post alpha) d₀ d₁)
    ∙ cong (cong post alpha ∙_) tails)
