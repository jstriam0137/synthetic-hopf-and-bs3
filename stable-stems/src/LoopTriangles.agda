{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopTriangles where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import SyntheticGeometry.BS3.DeloopedCoherence using (path-triangle)

module _ {ℓ : Level} {A : Type ℓ} where
  private
    natural : {T : Type ℓ} (f : T → T) (h : (x : T) → f x ≡ x) (x : T) → cong f (h x) ≡ h (f x)
    natural f h x = invEq (congEquiv (compPathrEquiv (h x)))
      (Square→compPath (λ i → h (h x i)))

    coincide : {x : A} → lUnit (refl {x = x}) ≡ rUnit refl
    coincide {x} = lUnit _ ∙ Square→compPath {A = x ≡ x}
      {p = refl} {q = rUnit refl} {r = refl} {s = lUnit refl}
      (λ i j k → lUnit-filler (refl {x = x}) i j k) ∙ sym (lUnit _)

    l-unit : {x y : A} (p : x ≡ y) → compPath-filler' refl p ≡ lUnit p
    l-unit = J (λ y p → compPath-filler' refl p ≡ lUnit p) refl

    left-base : {x : A} →
      assoc (refl {x = x}) refl refl ∙ cong (_∙ refl) (sym (lUnit refl))
      ≡ sym (lUnit (refl ∙ refl))
    left-base = cong (λ p → assoc refl refl refl ∙ cong (_∙ refl) (sym p)) coincide
      ∙ path-triangle refl refl
      ∙ cong (λ p → cong (refl ∙_) (sym p)) (l-unit refl)
      ∙ natural (refl ∙_) (λ p → sym (lUnit p)) refl

  left : {x y z : A} (p : x ≡ y) (q : y ≡ z) →
    assoc refl p q ∙ cong (_∙ q) (sym (lUnit p)) ≡ sym (lUnit (p ∙ q))
  left p = J (λ y p → ∀ {z} (q : y ≡ z) →
    assoc refl p q ∙ cong (_∙ q) (sym (lUnit p)) ≡ sym (lUnit (p ∙ q)))
    (J (λ z q → assoc refl refl q ∙ cong (_∙ q) (sym (lUnit refl))
      ≡ sym (lUnit (refl ∙ q))) left-base) p

  middle : {x y z : A} (p : x ≡ y) (q : y ≡ z) →
    assoc p refl q ∙ cong (_∙ q) (sym (rUnit p)) ≡ cong (p ∙_) (sym (lUnit q))
  middle p q = path-triangle p q ∙ cong (λ r → cong (p ∙_) (sym r)) (l-unit q)
