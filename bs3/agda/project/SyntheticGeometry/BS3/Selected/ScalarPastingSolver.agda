{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ScalarPastingSolver where

-- The literal scalar two-map pasting operation is an equivalence in
-- its second face. Its inverse chooses a derived calibration against a
-- prescribed final face; the section law retains that entire face.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path

module Pasting {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY}
  (g : X → Y) {a b c : X} {z : Y}
  (u : a ≡ b) (v : a ≡ c) (first : b ≡ c)
  (last : g c ≡ z) (target : g a ≡ z) (common : g b ≡ z)
  (source : u ∙ first ≡ refl ∙ v)
  (gauge : cong g first ∙ last ≡ common) where

  Calibration : Type ℓY
  Calibration = cong g v ∙ last ≡ target
  Face : Type ℓY
  Face = cong g u ∙ common ≡ (refl ∙ refl) ∙ target

  private
    p₀ = cong (cong g u ∙_) (sym gauge)
    p₁ = assoc (cong g u) (cong g first) last
    p₂ = cong (_∙ last) (sym (congFunct g u first))
    p₃ = cong (λ p → cong g p ∙ last) source
    p₄ = cong (_∙ last) (congFunct g refl v)
    p₅ = sym (assoc (cong g refl) (cong g v) last)
    p₇ = assoc (cong g refl) refl target

  equivalence : Calibration ≃ Face
  equivalence = compEquiv
    (compEquiv (compPathrEquiv (lUnit target)) (compPathlEquiv refl))
    (compEquiv (congEquiv (compPathlEquiv (cong g refl)))
      (compEquiv (compPathrEquiv p₇)
        (compEquiv (compPathlEquiv p₅)
          (compEquiv (compPathlEquiv p₄)
            (compEquiv (compPathlEquiv p₃)
              (compEquiv (compPathlEquiv p₂)
                (compEquiv (compPathlEquiv p₁) (compPathlEquiv p₀))))))))

  assemble : Calibration → Face
  assemble = equivFun equivalence

  paste : cong g v ∙ last ≡ refl ∙ target → Face
  paste reader = p₀ ∙ p₁ ∙ p₂ ∙ p₃ ∙ p₄ ∙ p₅
    ∙ cong (cong g refl ∙_) reader ∙ p₇

  formula : (calibration : Calibration)
    → assemble calibration
      ≡ p₀ ∙ p₁ ∙ p₂ ∙ p₃ ∙ p₄ ∙ p₅
        ∙ cong (cong g refl ∙_) (refl ∙ calibration ∙ lUnit target) ∙ p₇
  formula calibration = refl

  solve : Face → Calibration
  solve = invEq equivalence

  solve-law : (face : Face) → assemble (solve face) ≡ face
  solve-law = secEq equivalence
