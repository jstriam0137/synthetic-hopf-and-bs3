{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.RimMarkAlgebra where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws

module _ {ℓ : Level} {X : Type ℓ} {x y z : X} where
  abstract
    finish : (rim : x ≡ y) (tail alternate : y ≡ z) (point : x ≡ x) (mark : x ≡ z)
      → alternate ≡ tail
      → rim ∙ alternate ≡ point ∙ mark
      → point ≡ refl
      → rim ∙ tail ≡ mark
    finish rim tail alternate point mark readback comparison unit =
      cong (rim ∙_) (sym readback) ∙ comparison
      ∙ cong (_∙ mark) unit ∙ sym (lUnit mark)
