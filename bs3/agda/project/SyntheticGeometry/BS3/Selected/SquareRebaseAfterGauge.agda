{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareRebaseAfterGauge where

-- Change the prescribed outgoing normalizer gauge while retaining the
-- full induced face. This compares the literal image paths, not merely
-- their source and target values.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as I
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeImage as Image

private variable ℓX ℓY : Level

module At {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  {x x′ : I.Frame n s} {y y′ : I.Frame (f n) (f s)}
  (u : x ≡ x′) (v : y ≡ y′) (i : I.map f x ≡ y)
  (cell : I.Fill x) (raw : I.Fill y) (reading : I.read f i cell ≡ raw)
  (j₀ : I.map f x′ ≡ y′) where

  left : I.map f x′ ≡ y′ → I.map f x ≡ y′
  left j = cong (I.map f) u ∙ j
  start : I.map f x′ ≡ y′ → I.Fill y′
  start j = I.read f j (I.change u cell)

  change : {j₁ : I.map f x′ ≡ y′} (δ : j₀ ≡ j₁)
    (h : left j₁ ≡ i ∙ v)
    → Image.image f u v i j₀ (cong left δ ∙ h) cell raw reading
      ≡ cong start δ ∙ Image.image f u v i j₁ h cell raw reading
  change δ = J
    (λ j₁ δ → (h : left j₁ ≡ i ∙ v)
      → Image.image f u v i j₀ (cong left δ ∙ h) cell raw reading
        ≡ cong start δ ∙ Image.image f u v i j₁ h cell raw reading)
    (λ h → cong (λ face → Image.image f u v i j₀ face cell raw reading)
        (sym (lUnit h))
      ∙ lUnit (Image.image f u v i j₀ h cell raw reading)) δ
