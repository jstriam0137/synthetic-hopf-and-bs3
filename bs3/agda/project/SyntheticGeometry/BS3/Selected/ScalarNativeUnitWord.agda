{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ScalarNativeUnitWord where

-- The complete scalar target word after moving a contracted loop past
-- the actual endpoint edge. Every chosen unit and associator is kept.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import SyntheticGeometry.BS3.Selected.PointSaturationFunctor

private variable ℓ : Level

module Diagram {X : Type ℓ} {x y z w : X}
  (p : x ≡ y) (edge : y ≡ z) (tail : z ≡ w)
  (m : y ≡ y) (a : refl ≡ m) (n : z ≡ z) (b : refl ≡ n) where
  coordinate : refl ∙ edge ≡ edge ∙ refl
  coordinate = Square→compPath (λ t u → edge u)
  natural : m ∙ edge ≡ edge ∙ n
  natural = cong (_∙ edge) (sym a) ∙ coordinate ∙ cong (edge ∙_) b
  word : p ∙ edge ∙ tail ≡ p ∙ edge ∙ n ∙ tail
  word = cong (λ q → q ∙ edge ∙ tail) (rUnit p ∙ cong (p ∙_) a)
    ∙ sym (assoc p m (edge ∙ tail))
    ∙ cong (p ∙_) (assoc m edge tail)
    ∙ cong (λ q → p ∙ q ∙ tail) natural
    ∙ cong (p ∙_) (sym (assoc edge n tail))
  simple : p ∙ edge ∙ tail ≡ p ∙ edge ∙ n ∙ tail
  simple = cong (λ q → p ∙ edge ∙ q) (lUnit tail ∙ cong (_∙ tail) b)
  Conclusion = word ≡ simple

module Unit {X : Type ℓ} (x : X) where
  module D = Diagram (refl {x = x}) refl refl refl refl refl refl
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
  (p : x ≡ y) (edge : y ≡ z) (tail : z ≡ w)
  → Diagram.Conclusion p edge tail refl refl refl refl
standard {X = X} {x = x} p edge tail = J
  (λ y p → {z w : X} (edge : y ≡ z) (tail : z ≡ w)
    → Diagram.Conclusion p edge tail refl refl refl refl)
  (λ edge tail → J
    (λ z edge → {w : X} (tail : z ≡ w)
      → Diagram.Conclusion refl edge tail refl refl refl refl)
    (λ tail → J (λ w tail → Diagram.Conclusion refl refl tail refl refl refl refl)
      (Unit.comparison x) tail) edge tail) p edge tail

normalize : {X : Type ℓ} {x y z w : X}
  (p : x ≡ y) (edge : y ≡ z) (tail : z ≡ w)
  (m : y ≡ y) (a : refl ≡ m) (n : z ≡ z) (b : refl ≡ n)
  → Diagram.Conclusion p edge tail m a n b
normalize {z = z} p edge tail m a n b = J
  (λ m a → (n : z ≡ z) (b : refl ≡ n)
    → Diagram.Conclusion p edge tail m a n b)
  (λ n b → J (λ n b → Diagram.Conclusion p edge tail refl refl n b)
    (standard p edge tail) b) a n b
