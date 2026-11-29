{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ReflectedSourceUnit where

-- Remove the source right unit while retaining the exact congFunct
-- witness and its proved unit coherence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
import SyntheticGeometry.BS3.Selected.MapUnitCoherence as Unit

module Reading {ℓX ℓY} {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
  {a b : X} {z : Y} (c s : a ≡ b) (source : s ≡ c ∙ refl)
  (q : f b ≡ z) where
  m : a ≡ b → f a ≡ f b
  m = cong f
  u = cong m (rUnit c)
  v = rUnit (m c)
  k = congFunct f c refl
  source′ = source ∙ sym (rUnit c)

  undo : k ≡ sym u ∙ v
  undo = sym (compPathl-cancel (sym u) k)
    ∙ cong (sym u ∙_) (Unit.right-unit f c)

  mapped : cong m source ∙ k ≡ cong m source′ ∙ v
  mapped = cong (cong m source ∙_) undo
    ∙ assoc (cong m source) (sym u) v
    ∙ cong (_∙ v) (sym (congFunct m source (sym (rUnit c))))

  first = cong (λ p → cong f p ∙ q) source
  second = cong (_∙ q) k
  prefix = cong (_∙ q) (cong m source′)
  unit = cong (_∙ q) v
  factor : first ∙ second ≡ prefix ∙ unit
  factor = sym (congFunct (_∙ q) (cong m source) k)
    ∙ cong (cong (_∙ q)) mapped
    ∙ congFunct (_∙ q) (cong m source′) v
