{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarWeightHom where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _+_; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.List.Base using (List)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import HopfInvariantOne.Algebra.ColoredCobarWeight as Wt

module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → Wt.All (λ z → weight z ≡ weight a + weight b) (combine a b))
  (V : AbGroup ℓ-zero) (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (s : ℕ → Bool) where
  module W = Wt.At A weight combine preserves V twice
  G : ℕ → AbGroup ℓ-zero
  G j = ΠAbGroup {X = Vec.Vec A j} (λ _ → V)
  cut : ∀ j → AbGroupHom (G j) (G j)
  cut j .fst f as = W.gate (s (W.wt as)) (f as)
  cut j .snd = makeIsGroupHom (λ f g → funExt (λ as → W.gate-add (s (W.wt as)) (f as) (g as)))
  abstract
    square : ∀ j (f : G j .fst) → cut (suc j) .fst (W.Q.n-step f) ≡ W.Q.n-step (cut j .fst f)
    square j f = funExt (W.norm s f)
    idem : ∀ j (f : G j .fst) → cut j .fst (cut j .fst f) ≡ cut j .fst f
    idem j f = funExt (λ as → id (s (W.wt as)) (f as))
      where
      id : ∀ b v → W.gate b (W.gate b v) ≡ W.gate b v
      id false v = refl
      id true v = refl
