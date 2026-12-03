{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.JoinBoundarySecondInsertion where

-- Inserting the boundary on the other join factor reverses its loop.
-- The inverse occurs before homotopy truncation, without a sign premise.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import HopfInvariantOne.Serre.JoinSquareWord as Word

private variable ℓ : Level

module Normal {Z : Type ℓ} {l₀ : Z} where
  Eq : {b r₀ l r : Z} (c : l₀ ≡ b) (B : l₀ ≡ r₀) (D : l ≡ r₀) (u : r₀ ≡ r)
    (v : l ≡ l) → Type ℓ
  Eq c B D u v = Word.word c B D (sym v ∙∙ D ∙∙ u) (refl ∙∙ B ∙∙ u)
    ≡ sym (D ∙ sym B ∙ c) ∙∙ sym v ∙∙ (D ∙ sym B ∙ c)

  base : (v : l₀ ≡ l₀) → Eq refl refl refl refl v
  base v = (λ i → Word.word refl (rUnit refl i) (rUnit refl i) (trim (sym v) i) (refl ∙ refl))
    ∙ Word.axis-normalization refl refl refl refl (sym v)
    ∙ (λ i → sym (h i) ∙∙ sym v ∙∙ h i)
    where
    h : refl {x = l₀} ≡ refl ∙ refl ∙ refl
    h = rUnit refl ∙ cong (refl ∙_) (rUnit refl)
    trim : (v : l₀ ≡ l₀) → (v ∙∙ refl ∙∙ refl) ≡ v
    trim v = doubleCompPath-elim' v refl refl ∙ cong (v ∙_) (sym (rUnit refl)) ∙ sym (rUnit v)

  normalize : {b r₀ l r : Z} (c : l₀ ≡ b) (B : l₀ ≡ r₀) (D : l ≡ r₀) (u : r₀ ≡ r)
    (v : l ≡ l) → Eq c B D u v
  normalize c B D u v = J (λ _ c → Eq c B D u v)
    (J (λ _ u → Eq refl B D u v)
      (J (λ l t → (v : l ≡ l) → Eq refl B (sym t) refl v)
        (J (λ r₀ b → (v : r₀ ≡ r₀) → Eq refl b refl refl v) base B) (sym D) v) u) c

module Moving {B Z F : Type ℓ} (b₀ : B) (f₀ : F)
  (L : B → F → Z) (R : (b : B) → b₀ ≡ b → Z)
  (edge : (b : B) (q : b₀ ≡ b) (x : F) → L b x ≡ R b q) where

  module At {z : Z} (c : L b₀ f₀ ≡ z) (q : b₀ ≡ b₀) (x : F) where
    trace : R b₀ refl ≡ R b₀ q
    trace i = R (q i) (λ j → q (i ∧ j))
    at-edge : (x : F) → edge b₀ q x ≡ sym (cong (λ b → L b x) q) ∙∙ edge b₀ refl x ∙∙ trace
    at-edge x = cong fst (compPath-unique (sym (cong (λ b → L b x) q)) (edge b₀ refl x) trace
      (edge b₀ q x , λ i → edge (q i) (λ j → q (i ∧ j)) x)
      (_ , doubleCompPath-filler (sym (cong (λ b → L b x) q)) (edge b₀ refl x) trace))

    base-path = edge b₀ refl x ∙ sym (edge b₀ refl f₀) ∙ c
    formula : cong (λ b → L b f₀) q ≡ refl
      → Word.word c (edge b₀ refl f₀) (edge b₀ refl x) (edge b₀ q x) (edge b₀ q f₀)
        ≡ sym base-path ∙∙ sym (cong (λ b → L b x) q) ∙∙ base-path
    formula base-fixed = (λ i → Word.word c (edge b₀ refl f₀) (edge b₀ refl x)
        (at-edge x i) ((at-edge f₀ ∙ cong (λ v → sym v ∙∙ edge b₀ refl f₀ ∙∙ trace) base-fixed) i))
      ∙ Normal.normalize c (edge b₀ refl f₀) (edge b₀ refl x) trace (cong (λ b → L b x) q)
