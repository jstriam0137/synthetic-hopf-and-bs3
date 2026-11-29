{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.CodeReadings where

-- Composition laws for full vertex readings, including their label path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathl-cancel)

private
  variable ℓY ℓL : Level

remove-edge : {Y : Type ℓY} {x a b c d : Y}
  (vertex : x ≡ a) (same : x ≡ b) (old : b ≡ c) (new : a ≡ d) (labels : d ≡ c)
  → same ∙ old ≡ vertex ∙ (new ∙ labels)
  → (sym vertex ∙ same) ∙ old ≡ new ∙ labels
remove-edge vertex same old new labels p = sym (assoc (sym vertex) same old)
  ∙ cong (sym vertex ∙_) p ∙ compPathl-cancel (sym vertex) (new ∙ labels)

compose : {Y : Type ℓY} {L : Type ℓL} (ray : L → Y)
  {x y z : Y} {l m n : L}
  (old : x ≡ ray l) (middle : y ≡ ray m) (new : z ≡ ray n)
  (first : y ≡ x) (second : z ≡ y) (labels₁ : m ≡ l) (labels₂ : n ≡ m)
  → first ∙ old ≡ middle ∙ cong ray labels₁
  → second ∙ middle ≡ new ∙ cong ray labels₂
  → (second ∙ first) ∙ old ≡ new ∙ cong ray (labels₂ ∙ labels₁)
compose ray old middle new first second labels₁ labels₂ p q =
  sym (assoc second first old) ∙ cong (second ∙_) p
  ∙ assoc second middle (cong ray labels₁)
  ∙ cong (_∙ cong ray labels₁) q
  ∙ sym (assoc new (cong ray labels₂) (cong ray labels₁))
  ∙ cong (new ∙_) (sym (cong-∙ ray labels₂ labels₁))
