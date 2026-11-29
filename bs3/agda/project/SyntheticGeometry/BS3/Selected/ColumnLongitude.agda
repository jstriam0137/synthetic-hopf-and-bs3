{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ColumnLongitude where

-- Read an entire native join homotopy from its complete incidence
-- column.  Both pair-edge calibrations are retained in the cube.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import SyntheticGeometry.BS3.Selected.OuterColumns as O

private variable ℓA ℓB : Level

module Motion {A : Type ℓA} {B : Type ℓB} (v : A → A) (w : B → B)
  (left : (a : A) → Jn.inl (v a) ≡ Jn.inl {B = B} a) where
  X = Jn.join A B
  action : X → X
  action = Jn.join→ v w

  shape : B → O.Shape A X
  shape b .O.Shape.x₀ a = Jn.inl (v a)
  shape b .O.Shape.x₁ a = Jn.inl a
  shape b .O.Shape.y = Jn.inr (w b)
  shape b .O.Shape.z = Jn.inr b
  shape b .O.Shape.left a = left a
  shape b .O.Shape.incoming a = Jn.push (v a) (w b)
  shape b .O.Shape.outgoing a = Jn.push a b

  module Columns (columns : (b : B) → O.Column (shape b)) where
    sweep : (x : X) → action x ≡ x
    sweep (Jn.inl a) = left a
    sweep (Jn.inr b) = columns b .fst
    sweep (Jn.push a b i) j = columns b .snd a i j

    pair : (a b : A) (q : B) → Jn.inl a ≡ Jn.inl b
    pair a b q = O.pair (Jn.push a q) (Jn.push b q)
    incoming : (a b : A) (q : B)
      → cong action (pair a b q) ≡ pair (v a) (v b) (w q)
    incoming a b q = congFunct action (Jn.push a q) (sym (Jn.push b q))
    outgoing : (a b : A) (q : B)
      → pair a b q ≡ pair a b q
    outgoing a b q = congFunct (λ x → x) (Jn.push a q) (sym (Jn.push b q))

    raw : (a b : A) (q : B)
      → Square (left a) (left b) (cong action (pair a b q)) (pair a b q)
    raw a b q i j = sweep (pair a b q i) j

    forward : (a b : A) (q : B)
      → PathP (λ t → Square (left a) (left b) (incoming a b q t) (outgoing a b q t))
        (raw a b q) (O.read (columns q) a b)
    forward a b q t i j = congFunct (λ x → sweep x j)
      (Jn.push a q) (sym (Jn.push b q)) t i

    backward : (a b : A) (q : B)
      → PathP (λ t → Square (sym (left a)) (sym (left b))
          (outgoing a b q t) (incoming a b q t))
        (O.reverse (raw a b q)) (O.reverse (O.read (columns q) a b))
    backward a b q t i j = forward a b q t i (~ j)
