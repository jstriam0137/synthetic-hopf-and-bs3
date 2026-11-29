{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeImage where

-- The four-component image calculation is exactly the existing
-- SquareRebaseNaturality.image, including its final raw-square reading.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.SquareRebaseNaturality as Original
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as I
open import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeProof
  using (interchange) public

private variable ℓX ℓY : Level

image : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  {x x′ : I.Frame n s} {y y′ : I.Frame (f n) (f s)}
  (u : x ≡ x′) (v : y ≡ y′) (i : I.map f x ≡ y) (j : I.map f x′ ≡ y′)
  → cong (I.map f) u ∙ j ≡ i ∙ v
  → (cell : I.Fill x) (raw : I.Fill y) → I.read f i cell ≡ raw
  → I.read f j (I.change u cell) ≡ I.change v raw
image f u v i j h cell raw reading =
  cong (I.change j) (I.map-change f u cell)
  ∙ I.compose-change (cong (I.map f) u) j (R.map-square f cell)
  ∙ cong (λ p → I.change p (R.map-square f cell)) h
  ∙ sym (I.compose-change i v (R.map-square f cell))
  ∙ cong (I.change v) reading

private
  append : {A : Type ℓY} {a b c d e f : A}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e) (t : e ≡ f)
    → p ∙ q ∙ r ∙ s ∙ t ≡ (p ∙ q ∙ r ∙ s) ∙ t
  append p q r s t = cong (λ h → p ∙ q ∙ h) (assoc r s t)
    ∙ cong (p ∙_) (assoc q (r ∙ s) t)
    ∙ assoc p (q ∙ r ∙ s) t

image-slide : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  {x x′ : I.Frame n s} {y y′ : I.Frame (f n) (f s)}
  (u : x ≡ x′) (v : y ≡ y′) (i : I.map f x ≡ y) (j : I.map f x′ ≡ y′)
  (h : cong (I.map f) u ∙ j ≡ i ∙ v)
  (cell : I.Fill x) (raw : I.Fill y) (reading : I.read f i cell ≡ raw)
  → image f u v i j h cell raw reading
    ≡ I.slide f u v i j h cell ∙ cong (I.change v) reading
image-slide f u v i j h cell raw reading = append
  (cong (I.change j) (I.map-change f u cell))
  (I.compose-change (cong (I.map f) u) j (R.map-square f cell))
  (cong (λ p → I.change p (R.map-square f cell)) h)
  (sym (I.compose-change i v (R.map-square f cell)))
  (cong (I.change v) reading)

module Quad {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  {p q r t p′ q′ r′ t′ : n ≡ s}
  {a b c d a′ b′ c′ d′ : f n ≡ f s}
  (u : p ≡ p′) (v : q ≡ q′) (w : r ≡ r′) (z : t ≡ t′)
  (en : cong f p′ ≡ a′) (es : cong f q′ ≡ b′)
  (eo : cong f r′ ≡ c′) (ei : cong f t′ ≡ d′)
  (mn : cong f p ≡ a) (ms : cong f q ≡ b)
  (mo : cong f r ≡ c) (mi : cong f t ≡ d)
  (nn : a ≡ a′) (ns : b ≡ b′) (no : c ≡ c′) (ni : d ≡ d′)
  (hn : cong (cong f) u ∙ en ≡ mn ∙ nn)
  (hs : cong (cong f) v ∙ es ≡ ms ∙ ns)
  (ho : cong (cong f) w ∙ eo ≡ mo ∙ no)
  (hi : cong (cong f) z ∙ ei ≡ mi ∙ ni)
  (cell : R.Oriented p q r t) (raw : R.Oriented a b c d)
  (reading : E.change mn ms mo mi (R.map-square f cell) ≡ raw) where

  source : I.quad p q r t ≡ I.quad p′ q′ r′ t′
  source i = I.quad (u i) (v i) (w i) (z i)
  target : I.quad a b c d ≡ I.quad a′ b′ c′ d′
  target i = I.quad (nn i) (ns i) (no i) (ni i)
  before : I.map f (I.quad p q r t) ≡ I.quad a b c d
  before i I.top = mn i
  before i I.bottom = ms i
  before i I.outgoing = mo i
  before i I.incoming = mi i
  after : I.map f (I.quad p′ q′ r′ t′) ≡ I.quad a′ b′ c′ d′
  after i I.top = en i
  after i I.bottom = es i
  after i I.outgoing = eo i
  after i I.incoming = ei i
  face : cong (I.map f) source ∙ after ≡ before ∙ target
  face i j I.top = hn i j
  face i j I.bottom = hs i j
  face i j I.outgoing = ho i j
  face i j I.incoming = hi i j

  calculation : E.change en es eo ei (R.map-square f (E.change u v w z cell))
    ≡ E.change nn ns no ni raw
  calculation = image f source target before after face cell raw reading

  exact : calculation ≡ Original.image f u v w z en es eo ei
    mn ms mo mi nn ns no ni hn hs ho hi cell raw reading
  exact = refl
