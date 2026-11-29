{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.MixedReadingMarks where

-- Recalibrate only the inverse-circle reading in the exact physical
-- marked chart.  Its equivalence and complete cap point path are fixed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Polar.MarkedEquivalences as M
import SyntheticGeometry.BS3.Polar.MixedMarkedAdapters as A

module Construction {V T C X Y : Type₀} (j : J.join Bool T ≃ C)
  (cap : X ≃ J.join V C) (src : Bool → X) (node : Bool → C)
  (raw : (b : Bool) → cap .fst (src b) ≡ J.inr (node b))
  (at : (b : Bool) → j .fst (J.inl b) ≡ node b)
  (change : J.join Bool (J.join V T) ≃ Y) where
  module Fixed = A.Construction j cap src node raw at change using (exact; chart; outer)
  exact : ((b : Bool) → invEq j (node b) ≡ J.inl b)
    → M.Hom src (λ b → change .fst (J.inl b))
  exact reading .fst = Fixed.exact .fst
  exact reading .snd b = cong Fixed.chart (raw b) ∙ cong Fixed.outer (reading b)
  abstract
    calibrate : (reading : (b : Bool) → invEq j (node b) ≡ J.inl b)
      → ((b : Bool) → cong (invEq j) (sym (at b)) ∙ retEq j (J.inl b) ≡ reading b)
      → Fixed.exact ≡ exact reading
    calibrate reading reads t = Fixed.exact .fst , λ b →
      cong Fixed.chart (raw b) ∙ cong Fixed.outer (reads b t)
