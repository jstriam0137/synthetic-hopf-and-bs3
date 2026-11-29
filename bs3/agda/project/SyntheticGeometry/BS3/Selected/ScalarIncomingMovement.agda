{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ScalarIncomingMovement where

-- Cancel the same complete moving endpoint reading from both the
-- incoming calibration and the common-circle gauge.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.ScalarIncomingPasting as Scalar

module Move {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
  {a b c d : X} {z : Y}
  (u : a ≡ b) (v : c ≡ d) (before : a ≡ c) (first : b ≡ d)
  (last₀ last₁ : g d ≡ z) (target : g c ≡ z) (common : g b ≡ z)
  (source : u ∙ first ≡ before ∙ v) (motion : last₀ ≡ last₁)
  (gauge : cong g first ∙ last₁ ≡ common)
  (calibration : cong g v ∙ (last₁ ∙ refl) ≡ target) where

  module Before = Scalar.Diagram g u v before first last₀ target common
    (cong (cong g first ∙_) motion ∙ gauge)
  module After = Scalar.Diagram g u v before first last₁ target common gauge

  comparison : Before.assemble source
      (cong (λ last → cong g v ∙ (last ∙ refl)) motion ∙ calibration)
    ≡ After.assemble source calibration
  comparison =
    (λ t → Scalar.Diagram.assemble g u v before first (motion t) target common
      (cong (cong g first ∙_) (λ j → motion (t ∨ j)) ∙ gauge)
      source
      (cong (λ last → cong g v ∙ (last ∙ refl)) (λ j → motion (t ∨ j))
        ∙ calibration))
    ∙ cong₂ (λ p q → Scalar.Diagram.assemble g u v before first last₁ target common p source q)
      (sym (lUnit gauge)) (sym (lUnit calibration))
