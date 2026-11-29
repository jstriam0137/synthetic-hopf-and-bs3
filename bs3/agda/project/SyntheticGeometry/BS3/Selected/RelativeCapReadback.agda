{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.RelativeCapReadback where

-- Extract the complete cap equation from a path of a marked endpoint
-- and its cap together.  The endpoint type is arbitrary; no truncation
-- or uniqueness principle is used for target paths or squares.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Sigma

abstract
  path-cap : ∀ {ℓ} {A : Type ℓ} {base : A}
    (s t : Σ[ x ∈ A ] (x ≡ base)) (p : s ≡ t)
    → sym (cong fst p) ∙ snd s ≡ snd t
  path-cap s t p = J
    (λ t p → sym (cong fst p) ∙ snd s ≡ snd t)
    (sym (lUnit (snd s))) p
