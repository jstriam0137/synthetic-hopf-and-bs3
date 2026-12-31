{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module InterchangePaths where

-- Functoriality of path composition and of the loop obtained from an involution.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import EvenSquareNorm using (Zero)
import CancelTurns as D
open import Cubical.Foundations.Function using (_∘_)

abstract
  map : {X Y : Type} (f : X → Y) {x y z : X} (p : x ≡ y) (q : y ≡ z) →
    cong f (D._⊕_ p q) ≡ D._⊕_ (cong f p) (cong f q)
  map f p q = cong (cong f) (D.expose p q) ∙ cong-∙ f p q
    ∙ sym (D.expose (cong f p) (cong f q))

  pass : {X Y Z : Type} (T : X → X) (f : Y → Z) (u : X → Y)
    (p : (u ∘ T) ≡ u) (d : T ∘ T ≡ (λ x → x)) →
    D._⊕_ (cong (λ g → g ∘ T) p) p ≡ cong (u ∘_) d →
    Zero (λ g → g ∘ T) (f ∘ u) (cong ((f ∘ u) ∘_) d)
  pass T f u p d h = cong (f ∘_) p ,
    sym (map (f ∘_) (cong (λ g → g ∘ T) p) p) ∙ cong (cong (f ∘_)) h
