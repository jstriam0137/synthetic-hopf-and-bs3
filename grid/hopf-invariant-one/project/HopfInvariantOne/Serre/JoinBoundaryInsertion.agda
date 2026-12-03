{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.JoinBoundaryInsertion where

-- Insert a loop into the first relative input of the suspended join.
-- In the full fiber the two edges both move with this loop. Their
-- common left vertex cancels; the remaining monodromy is that of the
-- right vertex. These identities are in arbitrary types.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
import HopfInvariantOne.Serre.JoinSquareWord as Word
import HopfInvariantOne.Serre.JoinAxisAlgebra as Ax

private variable ℓ : Level

module Normal {Z : Type ℓ} {l₀ : Z} where
  Eq : {b r₀ l r : Z} (c : l₀ ≡ b) (B : l₀ ≡ r₀) (u : l₀ ≡ l) (D : l₀ ≡ r)
    (v : r ≡ r) → Type ℓ
  Eq c B u D v = Word.word c B (sym u ∙∙ B ∙∙ refl) (sym u ∙∙ D ∙∙ v) D
    ≡ sym (sym D ∙ c) ∙∙ v ∙∙ (sym D ∙ c)

  base : (v : l₀ ≡ l₀) → Eq refl refl refl refl v
  base v = (λ i → Word.word refl (rUnit refl i) (refl ∙ refl)
      (lUnit v (~ i)) (rUnit refl i))
    ∙ Word.axis-normalization refl refl refl refl v
    ∙ (λ i → sym (rUnit refl i) ∙∙ v ∙∙ rUnit refl i)

  normalize : {b r₀ l r : Z} (c : l₀ ≡ b) (B : l₀ ≡ r₀) (u : l₀ ≡ l) (D : l₀ ≡ r)
    (v : r ≡ r) → Eq c B u D v
  normalize c B u D v = J (λ _ c → Eq c B u D v)
    (J (λ _ B → Eq refl B u D v)
      (J (λ _ u → Eq refl refl u D v)
        (J (λ r D → (v : r ≡ r) → Eq refl refl refl D v) base D v) u) B) c

module Moving {A Z G : Type ℓ} (a₀ : A) (g₀ : G)
  (L : (a : A) → a₀ ≡ a → Z) (R : A → G → Z)
  (edge : (a : A) (p : a₀ ≡ a) (y : G) → L a p ≡ R a y) where

  module At {z : Z} (c : L a₀ refl ≡ z) (p : a₀ ≡ a₀) (y : G) where
    vertex : (i : I) → Z
    vertex i = L (p i) (λ j → p (i ∧ j))
    trace : L a₀ refl ≡ L a₀ p
    trace i = vertex i
    at-edge : (y : G) → edge a₀ p y ≡ sym trace ∙∙ edge a₀ refl y ∙∙ cong (λ a → R a y) p
    at-edge y = cong fst (compPath-unique (sym trace) (edge a₀ refl y) (cong (λ a → R a y) p)
      (edge a₀ p y , λ i → edge (p i) (λ j → p (i ∧ j)) y)
      (_ , doubleCompPath-filler (sym trace) (edge a₀ refl y) (cong (λ a → R a y) p)))

    formula : cong (λ a → R a g₀) p ≡ refl
      → Word.word c (edge a₀ refl g₀) (edge a₀ p g₀) (edge a₀ p y) (edge a₀ refl y)
        ≡ sym (sym (edge a₀ refl y) ∙ c) ∙∙ cong (λ a → R a y) p ∙∙ (sym (edge a₀ refl y) ∙ c)
    formula base-fixed = (λ i → Word.word c (edge a₀ refl g₀)
        ((at-edge g₀ ∙ cong (λ h → sym trace ∙∙ edge a₀ refl g₀ ∙∙ h) base-fixed) i)
        (at-edge y i) (edge a₀ refl y))
      ∙ Normal.normalize c (edge a₀ refl g₀) trace (edge a₀ refl y) (cong (λ a → R a y) p)

null-family-loop : {A Z : Type ℓ} (F : A → Z) {b : Z} (h : (a : A) → F a ≡ b)
  {a : A} (p : a ≡ a) → cong F p ≡ refl
null-family-loop F h {a} p = cong fst (compPath-unique (h a) refl (sym (h a))
    (cong F p , λ i j → h (p j) (~ i)) (_ , doubleCompPath-filler (h a) refl (sym (h a))))
  ∙ doubleCompPath-elim' (h a) refl (sym (h a))
  ∙ cong (h a ∙_) (sym (lUnit (sym (h a)))) ∙ rCancel (h a)
