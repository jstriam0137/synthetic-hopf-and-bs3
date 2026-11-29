{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ReflectedGeometryUnitWord where

-- Pure target path algebra for the constant-coordinate geometry word.
-- The source and map unit coherences are supplied separately, so every
-- edge and complete face here is an ordinary free path datum.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import SyntheticGeometry.BS3.Selected.PointSaturation

private variable ℓ : Level

module Diagram {X : Type ℓ} {x y z : X}
  (p : x ≡ y) (q : y ≡ z) (h : x ≡ z) (face : p ∙ q ≡ h)
  (move : z ≡ z) (tail : refl ∙ refl ≡ move) where
  coordinate : refl ∙ q ≡ q ∙ refl
  coordinate = Square→compPath (λ t u → q u)
  pair : p ∙ q ∙ refl ≡ h
  pair = cong (p ∙_) (sym (rUnit q)) ∙ face
  undo : p ∙ q ≡ h ∙ refl
  undo = sym (compPathr-cancel refl (p ∙ q))
    ∙ cong (_∙ refl) (sym (assoc p q refl))
    ∙ cong (_∙ refl) pair
  rest : (p ∙ refl) ∙ q ≡ h ∙ move
  rest = sym (assoc p refl q)
    ∙ cong (p ∙_) coordinate
    ∙ assoc p q refl
    ∙ cong (_∙ refl) undo
    ∙ sym (assoc h refl refl)
    ∙ cong (h ∙_) tail
  word : p ∙ q ≡ h ∙ move
  word = cong (_∙ q) (rUnit p) ∙ rest
  simple : p ∙ q ≡ h ∙ move
  simple = face ∙ rUnit h ∙ cong (h ∙_) (rUnit refl ∙ tail)
  Conclusion = word ≡ simple

module Unit {X : Type ℓ} (x : X) where
  module D = Diagram (refl {x = x}) refl (refl ∙ refl) refl (refl ∙ refl) refl
  left : I → I → I → X
  left r i j = saturatePointValue x x x r (D.word i j)
  right : I → I → I → X
  right r i j = saturatePointValue x x x r (D.simple i j)
  comparison : D.Conclusion
  comparison h i j = hcomp
    (λ r → λ { (h = i0) → left r i j
               ; (h = i1) → right r i j
               ; (i = i0) → left r i0 j
               ; (i = i1) → left r i1 j
               ; (j = i0) → x
               ; (j = i1) → x }) x

standard : {X : Type ℓ} {x y z : X} (p : x ≡ y) (q : y ≡ z)
  → Diagram.Conclusion p q (p ∙ q) refl (refl ∙ refl) refl
standard {X = X} {x = x} p q = J
  (λ y p → {z : X} (q : y ≡ z)
    → Diagram.Conclusion p q (p ∙ q) refl (refl ∙ refl) refl)
  (λ q → J (λ z q → Diagram.Conclusion refl q (refl ∙ q) refl (refl ∙ refl) refl)
    (Unit.comparison x) q) p q

normalize : {X : Type ℓ} {x y z : X}
  (p : x ≡ y) (q : y ≡ z) (h : x ≡ z) (face : p ∙ q ≡ h)
  (move : z ≡ z) (tail : refl ∙ refl ≡ move)
  → Diagram.Conclusion p q h face move tail
normalize {z = z} p q h face move tail = J
  (λ h face → (move : z ≡ z) (tail : refl ∙ refl ≡ move)
    → Diagram.Conclusion p q h face move tail)
  (λ move tail → J
    (λ move tail → Diagram.Conclusion p q (p ∙ q) refl move tail)
    (standard p q) tail) face move tail
