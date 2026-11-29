{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ScalarSourceUnitWord where

-- Exact prefix algebra of the reflected pole binding. The source-side
-- right units are removed before the mapped face, then reintroduced as
-- the retained tail unit at the endpoint edge.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import SyntheticGeometry.BS3.Selected.PointSaturationFunctor

private variable ℓ : Level

module Diagram {X : Type ℓ} {x y z w : X}
  (p : x ≡ y) (q : y ≡ z) (edge : z ≡ w)
  (h : x ≡ z) (face : p ∙ q ≡ h)
  (tail : w ≡ w) (unit : refl ∙ refl ≡ tail) where

  join-tail : p ∙ ((q ∙ edge ∙ refl) ∙ refl) ≡ (p ∙ q) ∙ edge ∙ (refl ∙ refl)
  join-tail = cong (p ∙_) (sym (assoc q (edge ∙ refl) refl))
    ∙ cong (λ r → p ∙ q ∙ r) (sym (assoc edge refl refl))
    ∙ assoc p q (edge ∙ refl ∙ refl)
  word : p ∙ ((q ∙ edge ∙ refl) ∙ refl) ≡ h ∙ edge ∙ tail
  word = join-tail ∙ cong (λ r → r ∙ edge ∙ (refl ∙ refl)) face
    ∙ cong (λ r → h ∙ edge ∙ r) unit
  front : p ∙ ((q ∙ edge ∙ refl) ∙ refl) ≡ p ∙ q ∙ edge
  front = cong (p ∙_) (cong (_∙ refl) (cong (q ∙_) (sym (rUnit edge)))
    ∙ sym (rUnit (q ∙ edge)))
  simple : p ∙ ((q ∙ edge ∙ refl) ∙ refl) ≡ h ∙ edge ∙ tail
  simple = front ∙ assoc p q edge ∙ cong (_∙ edge) face
    ∙ cong (h ∙_) (rUnit edge ∙ cong (edge ∙_) (rUnit refl ∙ unit))
  Conclusion = word ≡ simple

module Unit {X : Type ℓ} (x : X) where
  module D = Diagram (refl {x = x}) refl refl (refl ∙ refl) refl (refl ∙ refl) refl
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

standard : {X : Type ℓ} {x y z w : X}
  (p : x ≡ y) (q : y ≡ z) (edge : z ≡ w)
  → Diagram.Conclusion p q edge (p ∙ q) refl (refl ∙ refl) refl
standard {X = X} {x = x} p q edge = J
  (λ y p → {z w : X} (q : y ≡ z) (edge : z ≡ w)
    → Diagram.Conclusion p q edge (p ∙ q) refl (refl ∙ refl) refl)
  (λ q edge → J
    (λ z q → {w : X} (edge : z ≡ w)
      → Diagram.Conclusion refl q edge (refl ∙ q) refl (refl ∙ refl) refl)
    (λ edge → J (λ w edge → Diagram.Conclusion refl refl edge (refl ∙ refl) refl (refl ∙ refl) refl)
      (Unit.comparison x) edge) q edge) p q edge

normalize : {X : Type ℓ} {x y z w : X}
  (p : x ≡ y) (q : y ≡ z) (edge : z ≡ w)
  (h : x ≡ z) (face : p ∙ q ≡ h)
  (tail : w ≡ w) (unit : refl ∙ refl ≡ tail)
  → Diagram.Conclusion p q edge h face tail unit
normalize {w = w} p q edge h face tail unit = J
  (λ h face → (tail : w ≡ w) (unit : refl ∙ refl ≡ tail)
    → Diagram.Conclusion p q edge h face tail unit)
  (λ tail unit → J
    (λ tail unit → Diagram.Conclusion p q edge (p ∙ q) refl tail unit)
    (standard p q edge) unit) face tail unit
