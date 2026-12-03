{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.LongIntervalComparisonSquares where
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)

private
  paste : {A B C X Y Z : Pointed₀} (v : B →∙ C) (u : A →∙ B) (g : Y →∙ Z) (f : X →∙ Y)
    (h₂ : A →∙ X) (h₁ : B →∙ Y) (h₀ : C →∙ Z)
    → g ∘∙ h₁ ≡ h₀ ∘∙ v → f ∘∙ h₂ ≡ h₁ ∘∙ u
    → (g ∘∙ f) ∘∙ h₂ ≡ h₀ ∘∙ (v ∘∙ u)
  paste v u g f h₂ h₁ h₀ upper lower = ∘∙-assoc g f h₂ ∙ cong (g ∘∙_) lower
    ∙ sym (∘∙-assoc g h₁ u) ∙ cong (_∘∙ u) upper ∙ ∘∙-assoc h₀ v u

module At {C U : TowerSix ℓ-zero} (φ : TowerSixMap C U) where
  private
    module C = TowerSix C
    module U = TowerSix U
    module H = TowerSixMap φ
  lower = paste C.i₁ C.i₂ U.i₁ U.i₂ H.on₃ H.on₂ H.on₁ H.square₁ H.square₂
  upper = paste C.i₃ C.i₄ U.i₃ U.i₄ H.on₅ H.on₄ H.on₃ H.square₃ H.square₄
  module Cell {A B D : Pointed₀} (f : A →∙ B) (g : B →∙ D)
    (x : D →∙ C.X₁) (y : B →∙ C.X₃) (z : A →∙ C.X₅)
    (latch : x ∘∙ g ≡ (C.i₁ ∘∙ C.i₂) ∘∙ y) (corner : y ∘∙ f ≡ (C.i₃ ∘∙ C.i₄) ∘∙ z) where
    bottom = H.on₁ ∘∙ x
    middle = H.on₃ ∘∙ y
    top = H.on₅ ∘∙ z
    abstract
      latching : bottom ∘∙ g ≡ (U.i₁ ∘∙ U.i₂) ∘∙ middle
      latching = ∘∙-assoc H.on₁ x g ∙ cong (H.on₁ ∘∙_) latch ∙ sym (∘∙-assoc H.on₁ (C.i₁ ∘∙ C.i₂) y)
        ∙ cong (_∘∙ y) (sym lower) ∙ ∘∙-assoc (U.i₁ ∘∙ U.i₂) H.on₃ y
      corrected-corner : middle ∘∙ f ≡ (U.i₃ ∘∙ U.i₄) ∘∙ top
      corrected-corner = ∘∙-assoc H.on₃ y f ∙ cong (H.on₃ ∘∙_) corner ∙ sym (∘∙-assoc H.on₃ (C.i₃ ∘∙ C.i₄) z)
        ∙ cong (_∘∙ z) (sym upper) ∙ ∘∙-assoc (U.i₃ ∘∙ U.i₄) H.on₅ z
