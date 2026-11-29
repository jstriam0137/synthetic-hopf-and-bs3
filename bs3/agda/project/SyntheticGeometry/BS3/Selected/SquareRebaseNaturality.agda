{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareRebaseNaturality where

-- Naturality of a complete four-edge rebasing.  The comparison keeps
-- the original square as a variable; no fixed square space is truncated.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E

private variable ℓX ℓY : Level

image : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  {p q r t p′ q′ r′ t′ : n ≡ s}
  {a b c d a′ b′ c′ d′ : f n ≡ f s}
  (u : p ≡ p′) (v : q ≡ q′) (w : r ≡ r′) (z : t ≡ t′)
  (en : cong f p′ ≡ a′) (es : cong f q′ ≡ b′)
  (eo : cong f r′ ≡ c′) (ei : cong f t′ ≡ d′)
  (mn : cong f p ≡ a) (ms : cong f q ≡ b)
  (mo : cong f r ≡ c) (mi : cong f t ≡ d)
  (nn : a ≡ a′) (ns : b ≡ b′) (no : c ≡ c′) (ni : d ≡ d′)
  → cong (cong f) u ∙ en ≡ mn ∙ nn
  → cong (cong f) v ∙ es ≡ ms ∙ ns
  → cong (cong f) w ∙ eo ≡ mo ∙ no
  → cong (cong f) z ∙ ei ≡ mi ∙ ni
  → (cell : R.Oriented p q r t) (read : R.Oriented a b c d)
  → E.change mn ms mo mi (R.map-square f cell) ≡ read
  → E.change en es eo ei (R.map-square f (E.change u v w z cell))
    ≡ E.change nn ns no ni read
image f u v w z en es eo ei mn ms mo mi nn ns no ni
  hn hs ho hi cell read reading =
  cong (E.change en es eo ei) (E.map-change f u v w z cell)
  ∙ E.compose-change (cong (cong f) u) (cong (cong f) v)
      (cong (cong f) w) (cong (cong f) z)
      en es eo ei (R.map-square f cell)
  ∙ (λ k → E.change (hn k) (hs k) (ho k) (hi k) (R.map-square f cell))
  ∙ sym (E.compose-change mn ms mo mi nn ns no ni (R.map-square f cell))
  ∙ cong (E.change nn ns no ni) reading

