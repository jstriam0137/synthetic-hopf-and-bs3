{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PairReflectionPoleDiagram where

-- The literal pair-reflection calculation when both coordinate paths
-- are constant.  This retains its selected associators, constant-square
-- conversions, and gauge readbacks for the pole comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

module Diagram {ℓ} {T : Type ℓ} {a b c d : T}
  (p : a ≡ b) (q : b ≡ c) (r : a ≡ d) (s : d ≡ c)
  (face : p ∙ q ≡ r ∙ s)
  (q₀ : b ≡ c) (r₀ : a ≡ d)
  (outgoing : q₀ ≡ q ∙ refl)
  (incoming : r₀ ≡ r ∙ refl ∙ refl) where

  coordinate : refl ∙ s ≡ s ∙ refl
  coordinate = Square→compPath (λ t u → s u)

  before-last : p ∙ (q ∙ refl) ≡ r ∙ refl ∙ s
  before-last = assoc p q refl
    ∙ cong (_∙ refl) face
    ∙ sym (assoc r s refl)
    ∙ cong (r ∙_) (sym coordinate)

  after-last : (r ∙ refl ∙ s) ∙ refl ≡ (r ∙ refl ∙ refl) ∙ s
  after-last = sym (assoc r (refl ∙ s) refl)
    ∙ cong (r ∙_) (sym (assoc refl s refl))
    ∙ cong (λ u → r ∙ refl ∙ u) (sym coordinate)
    ∙ cong (r ∙_) (assoc refl refl s)
    ∙ assoc r (refl ∙ refl) s

  image : p ∙ q₀ ∙ refl ≡ r₀ ∙ s
  image = cong (λ u → p ∙ u ∙ refl) outgoing
    ∙ assoc p (q ∙ refl) refl
    ∙ cong (_∙ refl) before-last
    ∙ after-last
    ∙ cong (_∙ s) (sym incoming)

  out-readback : q₀ ≡ q
  out-readback = outgoing ∙ sym (rUnit q)

  in-readback : r₀ ≡ r
  in-readback = incoming
    ∙ cong (r ∙_) (sym (rUnit refl))
    ∙ sym (rUnit r)

  left right : p ∙ q₀ ∙ refl ≡ r ∙ s
  left = image ∙ cong (_∙ s) in-readback
  right = cong (λ u → p ∙ u ∙ refl) out-readback
    ∙ cong (p ∙_) (sym (rUnit q))
    ∙ face

  Conclusion : Type ℓ
  Conclusion = left ≡ right
