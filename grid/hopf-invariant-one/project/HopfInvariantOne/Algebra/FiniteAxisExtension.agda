{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.FiniteAxisExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.FinData.Base as F
import Cubical.Data.FinData.Properties as FP
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)

module Sum (G : AbGroup ℓ-zero) where
  module A = AbGroupStr (G .snd)
  total : ∀ n → (F.Fin n → G .fst) → G .fst
  total zero f = A.0g
  total (suc n) f = f F.zero A.+ total n (λ j → f (F.suc j))
  zeros : ∀ n f → ((i : F.Fin n) → f i ≡ A.0g) → total n f ≡ A.0g
  zeros zero f h = refl
  zeros (suc n) f h = cong₂ A._+_ (h F.zero) (zeros n _ λ j → h (F.suc j)) ∙ A.+IdL _
  only : ∀ {n} (j : F.Fin n) f → (∀ i → (i ≡ j → ⊥) → f i ≡ A.0g) → total n f ≡ f j
  only {suc n} F.zero f h = cong (f F.zero A.+_) (zeros n _ λ i → h (F.suc i) FP.snotz) ∙ A.+IdR _
  only (F.suc j) f h = cong₂ A._+_ (h F.zero FP.znots) (only j _ λ i ne → h (F.suc i) (λ e → ne (FP.injSucFin e))) ∙ A.+IdL _
  add : ∀ n (f g : F.Fin n → G .fst) → total n (λ i → f i A.+ g i) ≡ total n f A.+ total n g
  add zero f g = sym (A.+IdL _)
  add (suc n) f g = cong ((f F.zero A.+ g F.zero) A.+_) (add n _ _) ∙ AbGroupTheory.comm-4 G _ _ _ _

map-total : {A B : AbGroup ℓ-zero} (h : AbGroupHom A B) (n : ℕ) (f : F.Fin n → A .fst)
  → h .fst (Sum.total A n f) ≡ Sum.total B n (λ i → h .fst (f i))
map-total h zero f = IsGroupHom.pres1 (h .snd)
map-total {B = B} h (suc n) f = IsGroupHom.pres· (h .snd) _ _
  ∙ cong (AbGroupStr._+_ (B .snd) _) (map-total h n _)

module At (n : ℕ) (A : AbGroup ℓ-zero) (H : F.Fin n → AbGroup ℓ-zero)
  (coord : ∀ i → AbGroupHom A (H i)) (cell : ∀ i → H i .fst → A .fst)
  (same : ∀ i x → coord i .fst (cell i x) ≡ x)
  (off : ∀ i j → (i ≡ j → ⊥) → ∀ x → coord j .fst (cell i x) ≡ AbGroupStr.0g (H j .snd)) where
  module To (B : AbGroup ℓ-zero) (ρ : ∀ i → AbGroupHom (H i) B) where
    extend : AbGroupHom A B
    extend .fst x = Sum.total B n (λ i → ρ i .fst (coord i .fst x))
    extend .snd = makeIsGroupHom λ x y → cong (Sum.total B n) (funExt λ i →
      cong (ρ i .fst) (IsGroupHom.pres· (coord i .snd) x y) ∙ IsGroupHom.pres· (ρ i .snd) _ _) ∙ Sum.add B n _ _
    on : ∀ i x → extend .fst (cell i x) ≡ ρ i .fst x
    on i x = Sum.only B i _ (λ j ne → cong (ρ j .fst) (off i j (λ e → ne (sym e)) x) ∙ IsGroupHom.pres1 (ρ j .snd))
      ∙ cong (ρ i .fst) (same i x)

  module Unique (separate : ∀ x y → ((i : F.Fin n) → coord i .fst x ≡ coord i .fst y) → x ≡ y) where
    decompose : ∀ x → Sum.total A n (λ i → cell i (coord i .fst x)) ≡ x
    decompose x = separate _ x λ j → map-total (coord j) n _ ∙ Sum.only (H j) j _ (λ i ne → off i j ne _) ∙ same j _
    agree : (B : AbGroup ℓ-zero) (f g : AbGroupHom A B) → (∀ i x → f .fst (cell i x) ≡ g .fst (cell i x)) → ∀ x → f .fst x ≡ g .fst x
    agree B f g h x = cong (f .fst) (sym (decompose x)) ∙ map-total f n _ ∙ cong (Sum.total B n) (funExt λ i → h i _)
      ∙ sym (map-total g n _) ∙ cong (g .fst) (decompose x)
