{-# OPTIONS --safe --cubical #-}

-- Preserve a complete constant-input cell path when its matching edge
-- is prefixed by reflexivity. This is the only filler needed at each
-- source layer of the environment interpreter.
module Hopf.Foundations.NormalizedCellLeftUnit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)

private
  variable
    ℓX ℓB : Level

abstract
  prependReflexivity : {X : Type ℓX} {B : Type ℓB}
    (constant : X → B) (x : X) {b : B} (keep : constant x ≡ b)
    (cell : Σ X (λ y → b ≡ constant y))
    (normal : PathP (λ i → Σ X (λ y → keep i ≡ constant y)) (x , refl) cell) →
    PathP (λ i → Σ X (λ y → keep i ≡ constant y))
      (x , refl) (fst cell , refl ∙ snd cell)
  prependReflexivity constant x keep cell normal i = hcomp
    (λ j → λ { (i = i0) → x , refl
               ; (i = i1) → fst cell , lUnit (snd cell) j })
    (normal i)
