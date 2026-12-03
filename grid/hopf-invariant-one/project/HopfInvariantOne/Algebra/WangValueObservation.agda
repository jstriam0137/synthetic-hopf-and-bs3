{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.WangValueObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import HopfInvariantOne.Algebra.WangBoundedValues as Wang

private
  module Evaluation (T : AbGroup ℓ-zero) (D : Type₀) (value : D → T .fst)
    (nonzero : (d : D) → value d ≡ AbGroupStr.0g (T .snd) → ⊥)
    (G : AbGroup ℓ-zero) (v : G .fst) where
    record Reading : Type₀ where
      field
        steps : D
        observe : AbGroupHom G T
        computes : observe .fst v ≡ value steps
    contradicts : v ≡ AbGroupStr.0g (G .snd) → Reading → ⊥
    contradicts zero-value r = nonzero (Reading.steps r)
      (sym (Reading.computes r) ∙ cong (Reading.observe r .fst) zero-value
        ∙ IsGroupHom.pres1 (Reading.observe r .snd))

module At (last : ℕ) (G : AbGroup ℓ-zero) (v : G .fst) where
  private module V = Wang.At last using (Data; module With)
  open Evaluation (Wang.O.Target last) V.Data (λ d → V.Data.value d last ≤-refl)
    V.With.nonzero G v public using (Reading; contradicts)
