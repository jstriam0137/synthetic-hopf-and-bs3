{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.SmashFaceTransfer where
open import Cubical.Foundations.Prelude
import HopfInvariantOne.Geometry.RelativeVertexNormalization as Rel

-- Keep the spaces, maps, and squares neutral while composing them.
face : ∀ {ℓ} {X Y Z : Type ℓ} (f : X → Z) (g : X → Y) (h : Y → Z)
  (w : (a : X) → f a ≡ h (g a)) {a b : X} (p : a ≡ b)
  {a' b' : Y} (l : g a ≡ a') (r : g b ≡ b') (q : a' ≡ b')
  → PathP (λ t → l t ≡ r t) (cong g p) q →
  {c d : Z} (s : h a' ≡ c) (t : h b' ≡ d) →
  PathP (λ i → (w a ∙ cong h l ∙ s) i ≡ (w b ∙ cong h r ∙ t) i)
    (cong f p) (sym s ∙∙ cong h q ∙∙ t)
face f g h w {a} {b} p l r q H s t = Rel.stack (w a) (w b) (cong h l ∙ s) (cong h r ∙ t)
  (cong f p) (cong h (cong g p)) (sym s ∙∙ cong h q ∙∙ t)
  (λ i j → w (p j) i)
  (Rel.stack (cong h l) (cong h r) s t (cong h (cong g p)) (cong h q) (sym s ∙∙ cong h q ∙∙ t)
    (λ i j → h (H i j)) (doubleCompPath-filler (sym s) (cong h q) t))
