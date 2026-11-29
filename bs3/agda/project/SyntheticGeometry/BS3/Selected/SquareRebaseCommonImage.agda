{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.SquareRebaseCommonImage where

-- Absorb an inverse final-gauge adjustment into the literal complete
-- normalizer image, retaining its full face and its final cell path.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeImage as Image
import SyntheticGeometry.BS3.Selected.SquareRebaseAfterGauge as After

private variable ℓX ℓY : Level

module At {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {n s : X}
  {x x′ : T.Frame n s} {y y′ : T.Frame (f n) (f s)}
  (u : x ≡ x′) (v : y ≡ y′) (i : T.map f x ≡ y)
  (j common : T.map f x′ ≡ y′)
  (δ : j ≡ common) (h : cong (T.map f) u ∙ j ≡ i ∙ v)
  (cell : T.Fill x) (raw : T.Fill y) (reading : T.read f i cell ≡ raw)
  {final : T.Fill y′} (tail : T.change v raw ≡ final) where

  face : cong (T.map f) u ∙ common ≡ i ∙ v
  face = cong (cong (T.map f) u ∙_) (sym δ) ∙ h
  adjustment : T.read f j (T.change u cell) ≡ T.read f common (T.change u cell)
  adjustment = cong (λ p → T.read f p (T.change u cell)) δ
  image : T.read f common (T.change u cell) ≡ final
  image = Image.image f u v i common face cell raw reading ∙ tail
  comparison : sym adjustment ∙ Image.image f u v i j h cell raw reading ∙ tail ≡ image
  comparison = assoc (sym adjustment) (Image.image f u v i j h cell raw reading) tail
    ∙ cong (_∙ tail) (sym (After.At.change f u v i cell raw reading common (sym δ) h))
