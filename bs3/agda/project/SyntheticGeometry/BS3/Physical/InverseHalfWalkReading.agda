{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.InverseHalfWalkReading where

-- Normalize an entire signed arc through an equivalence, retaining
-- both endpoint paths and the actual reflected endpoint correction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Physical.HalfWalkReading as R

module Reading {ℓ : Level} {X Y : Type ℓ} (e : X ≃ Y) where
  module I = R.Inverse e using (point; reading)
  abstract
    half : (a : X → X) (arc : (x : X) → x ≡ a x)
      {x x′ : X} {y y′ : Y} (n : e .fst x ≡ y) (s : e .fst x′ ≡ y′)
      (b : a x ≡ x′) (p : x ≡ x′) (q : y ≡ y′)
      → arc x ∙ b ≡ p → (sym n ∙ cong (e .fst) p) ∙ s ≡ q
      → arc (invEq e y) ∙ ((cong a (sym (I.point n)) ∙ b) ∙ I.point s)
        ≡ cong (invEq e) q
    half a arc n s b p q original normal =
      R.endpoint-half a arc (sym (I.point n)) (sym (I.point s)) b
      ∙ cong (λ p → (sym (I.point n) ∙ p) ∙ I.point s) original
      ∙ sym (I.reading p n s) ∙ cong (cong (invEq e)) normal
