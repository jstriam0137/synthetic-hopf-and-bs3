{-# OPTIONS --safe --cubical --guardedness --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierReadComposition where

-- Composition of the complete raw column-reading naturality frame.
-- Both free edges and the whole square remain in the frame.  Applying
-- FunctorialConcatenation.composition to every incident row supplies the
-- higher cell; the row-evaluation congFunct correction identifies its
-- pointwise paste with the literal concatenation of complete frames.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.CarrierLongitude as L
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as F

private variable ℓA ℓX ℓY ℓZ : Level

-- The second free edge is the backward incoming edge of Oriented.
-- This convention makes every row a literal OuterColumns.pair.
Frame : {X : Type ℓX} {x x′ y y′ : X}
  → x ≡ y → x′ ≡ y′ → Type ℓX
Frame {x = x} {x′} {y} {y′} p q =
  Σ[ outgoing ∈ x ≡ y′ ] Σ[ backward ∈ y ≡ x′ ]
    Square outgoing backward p (sym q)

row : {X : Type ℓX} {x x′ y y′ : X} {p : x ≡ y} {q : x′ ≡ y′}
  (i : I) → Frame p q → p i ≡ sym q i
row i z = z .snd .snd i

post : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {x x′ y y′ : X} {p : x ≡ y} {q : x′ ≡ y′}
  → Frame p q → Frame (cong f p) (cong f q)
post f z .fst = cong f (z .fst)
post f z .snd .fst = cong f (z .snd .fst)
post f z .snd .snd i j = f (z .snd .snd i j)

read : {A : Type ℓA} {X : Type ℓX} {d : O.Shape A X}
  (c : O.Column d) (a b : A)
  → Frame (sym (O.Shape.left d a)) (O.Shape.left d b)
read {d = d} c a b .fst = O.pair (O.Shape.outgoing d a) (O.Shape.outgoing d b)
read {d = d} c a b .snd .fst = O.pair (O.Shape.incoming d a) (O.Shape.incoming d b)
read c a b .snd .snd = L.read c a b

natural : {A : Type ℓA} {X : Type ℓX} {Y : Type ℓY}
  (f : X → Y) {d : O.Shape A X} (c : O.Column d) (a b : A)
  → post f (read c a b) ≡ read (O.map-column f c) a b
natural f {d} c a b t .fst =
  O.pair-map f (O.Shape.outgoing d a) (O.Shape.outgoing d b) t
natural f {d} c a b t .snd .fst =
  O.pair-map f (O.Shape.incoming d a) (O.Shape.incoming d b) t
natural f c a b t .snd .snd = L.read-map f c a b t

module Composition {A : Type ℓA} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {d : O.Shape A X} (c : O.Column d) (a b : A) where

  first = cong (post g) (natural f c a b)
  second = natural g (O.map-column f c) a b
  direct = natural (g ∘ f) c a b
  pasted = first ∙ second

  row-composition : (i : I)
    → cong (row i) direct ≡ cong (row i) pasted
  row-composition i = F.composition f g
      (λ t → c .snd a t (~ i)) (sym (λ t → c .snd b t (~ i)))
    ∙ sym (congFunct (row i) first second)

  complete : direct ≡ pasted
  complete h t .fst = row-composition i0 h t
  complete h t .snd .fst = row-composition i1 h t
  complete h t .snd .snd i j = row-composition i h t j

  outgoing : cong (cong fst) complete
    ≡ F.composition f g (O.Shape.outgoing d a) (sym (O.Shape.outgoing d b))
      ∙ sym (congFunct fst first second)
  outgoing = refl

  incoming : cong (cong (λ z → z .snd .fst)) complete
    ≡ F.composition f g (O.Shape.incoming d a) (sym (O.Shape.incoming d b))
      ∙ sym (congFunct (λ z → z .snd .fst) first second)
  incoming = refl

composition : {A : Type ℓA} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {d : O.Shape A X} (c : O.Column d) (a b : A)
  → natural (g ∘ f) c a b
    ≡ cong (post g) (natural f c a b) ∙ natural g (O.map-column f c) a b
composition = Composition.complete
