{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.ThreeCycle where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.Octahedral.FiniteCoordinates

cycle reverse : S.Axis → S.Axis
cycle S.x₀ = S.x₁
cycle S.x₁ = S.x₂
cycle S.x₂ = S.x₀
reverse S.x₀ = S.x₂
reverse S.x₁ = S.x₀
reverse S.x₂ = S.x₁

three-function : S.Axis → S.Axis → S.Axis → S.Axis → S.Axis
three-function a b c S.x₀ = a
three-function a b c S.x₁ = b
three-function a b c S.x₂ = c

Classified : (S.Axis → S.Axis) → Type
Classified n = ((j : S.Axis) → ¬ (n j ≡ j))
  → ((j : S.Axis) → n (n (n j)) ≡ j) → (n ≡ cycle) ⊎ (n ≡ reverse)

classify-values : (a b c : S.Axis) → Classified (three-function a b c)
classify-values S.x₀ S.x₀ S.x₀ free period = Empty.rec (free S.x₀ refl)
classify-values S.x₀ S.x₀ S.x₁ free period = Empty.rec (free S.x₀ refl)
classify-values S.x₀ S.x₀ S.x₂ free period = Empty.rec (free S.x₀ refl)
classify-values S.x₀ S.x₁ S.x₀ free period = Empty.rec (free S.x₀ refl)
classify-values S.x₀ S.x₁ S.x₁ free period = Empty.rec (free S.x₀ refl)
classify-values S.x₀ S.x₁ S.x₂ free period = Empty.rec (free S.x₀ refl)
classify-values S.x₀ S.x₂ S.x₀ free period = Empty.rec (free S.x₀ refl)
classify-values S.x₀ S.x₂ S.x₁ free period = Empty.rec (free S.x₀ refl)
classify-values S.x₀ S.x₂ S.x₂ free period = Empty.rec (free S.x₀ refl)
classify-values S.x₁ S.x₀ S.x₀ free period = Empty.rec (neq₁₀ (period S.x₀))
classify-values S.x₁ S.x₀ S.x₁ free period = Empty.rec (neq₁₀ (period S.x₀))
classify-values S.x₁ S.x₀ S.x₂ free period = Empty.rec (free S.x₂ refl)
classify-values S.x₁ S.x₁ S.x₀ free period = Empty.rec (free S.x₁ refl)
classify-values S.x₁ S.x₁ S.x₁ free period = Empty.rec (free S.x₁ refl)
classify-values S.x₁ S.x₁ S.x₂ free period = Empty.rec (free S.x₁ refl)
classify-values S.x₁ S.x₂ S.x₀ free period = inl (funExt λ { S.x₀ → refl ; S.x₁ → refl ; S.x₂ → refl })
classify-values S.x₁ S.x₂ S.x₁ free period = Empty.rec (neq₁₀ (period S.x₀))
classify-values S.x₁ S.x₂ S.x₂ free period = Empty.rec (free S.x₂ refl)
classify-values S.x₂ S.x₀ S.x₀ free period = Empty.rec (neq₂₀ (period S.x₀))
classify-values S.x₂ S.x₀ S.x₁ free period = inr (funExt λ { S.x₀ → refl ; S.x₁ → refl ; S.x₂ → refl })
classify-values S.x₂ S.x₀ S.x₂ free period = Empty.rec (free S.x₂ refl)
classify-values S.x₂ S.x₁ S.x₀ free period = Empty.rec (free S.x₁ refl)
classify-values S.x₂ S.x₁ S.x₁ free period = Empty.rec (free S.x₁ refl)
classify-values S.x₂ S.x₁ S.x₂ free period = Empty.rec (free S.x₁ refl)
classify-values S.x₂ S.x₂ S.x₀ free period = Empty.rec (neq₂₀ (period S.x₀))
classify-values S.x₂ S.x₂ S.x₁ free period = Empty.rec (neq₂₀ (period S.x₀))
classify-values S.x₂ S.x₂ S.x₂ free period = Empty.rec (free S.x₂ refl)

classify : (n : S.Axis → S.Axis) → Classified n
classify n = subst Classified (funExt λ { S.x₀ → refl ; S.x₁ → refl ; S.x₂ → refl })
  (classify-values (n S.x₀) (n S.x₁) (n S.x₂))
