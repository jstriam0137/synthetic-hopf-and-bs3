{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteBlockParity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; true; _and_; _⊕_; false≢true; ⊕-identityʳ; ⊕-assoc; ⊕-comm)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
import Cubical.Data.FinData as F
import Cubical.Data.Empty as E

private
  product : (n : ℕ) → (F.Fin n → Bool) → Bool
  product zero h = true
  product (suc n) h = h F.zero and product n (λ i → h (F.suc i))
  left : ∀ a b → a and b ≡ true → a ≡ true
  left false b p = p
  left true b p = refl
  right : ∀ a b → a and b ≡ true → b ≡ true
  right false b p = E.rec (false≢true p)
  right true b p = p
  project : ∀ n h → product n h ≡ true → (i : F.Fin n) → h i ≡ true
  project zero h p ()
  project (suc n) h p F.zero = left (h F.zero) _ p
  project (suc n) h p (F.suc i) = project n (λ a → h (F.suc a)) (right (h F.zero) _ p) i
  unite : ∀ n h → ((i : F.Fin n) → h i ≡ true) → product n h ≡ true
  unite zero h on = refl
  unite (suc n) h on = cong₂ _and_ (on F.zero) (unite n (λ i → h (F.suc i)) (λ i → on (F.suc i)))
  sum : (n : ℕ) → (F.Fin n → Bool) → Bool
  sum zero h = false
  sum (suc n) h = h F.zero ⊕ sum n (λ i → h (F.suc i))
  shuffle : ∀ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  shuffle a b c d = ⊕-assoc (a ⊕ b) c d ∙ cong (_⊕ d)
    (sym (⊕-assoc a b c) ∙ cong (a ⊕_) (⊕-comm b c) ∙ ⊕-assoc a c b) ∙ sym (⊕-assoc (a ⊕ c) b d)
  additive : ∀ n (f g : F.Fin n → Bool) → sum n (λ i → f i ⊕ g i) ≡ sum n f ⊕ sum n g
  additive zero f g = refl
  additive (suc n) f g = cong ((f F.zero ⊕ g F.zero) ⊕_) (additive n (λ i → f (F.suc i)) (λ i → g (F.suc i)))
    ∙ shuffle (f F.zero) (g F.zero) (sum n (λ i → f (F.suc i))) (sum n (λ i → g (F.suc i)))
  none : ∀ n h → ((i : F.Fin n) → h i ≡ false) → sum n h ≡ false
  none zero h off = refl
  none (suc n) h off = cong₂ _⊕_ (off F.zero) (none n (λ i → h (F.suc i)) (λ i → off (F.suc i)))
  sole : ∀ {n} (i : F.Fin n) h → ((j : F.Fin n) → (j ≡ i → E.⊥) → h j ≡ false) → sum n h ≡ h i
  sole {suc n} F.zero h off = cong (h F.zero ⊕_) (none n (λ j → h (F.suc j)) (λ j → off (F.suc j) F.snotz)) ∙ ⊕-identityʳ (h F.zero)
  sole {suc n} (F.suc i) h off = cong₂ _⊕_ (off F.zero F.znots)
    (sole i (λ j → h (F.suc j)) (λ j ne → off (F.suc j) (λ p → ne (F.injSucFin p))))

module At {A : Type₀} (order : isFinOrd A) where
  private
    n = order .fst
    e : F.Fin n ≃ A
    e = compEquiv FinData≃SumFin (invEquiv (order .snd))
  all : (A → Bool) → Bool
  all h = product n (λ i → h (e .fst i))
  take : ∀ h → all h ≡ true → ∀ a → h a ≡ true
  take h p a = sym (cong h (secEq e a)) ∙ project n _ p (invEq e a)
  all-true : ∀ h → (∀ a → h a ≡ true) → all h ≡ true
  all-true h p = unite n _ (λ i → p (e .fst i))
  parity : (A → Bool) → Bool
  parity h = sum n (λ i → h (e .fst i))
  parity-add : ∀ f g → parity (λ a → f a ⊕ g a) ≡ parity f ⊕ parity g
  parity-add f g = additive n (λ i → f (e .fst i)) (λ i → g (e .fst i))
  zeroes : ∀ h → (∀ a → h a ≡ false) → parity h ≡ false
  zeroes h p = none n _ (λ i → p (e .fst i))
  single : (a : A) (h : A → Bool) → (∀ b → (b ≡ a → E.⊥) → h b ≡ false) → parity h ≡ h a
  single a h off = sole (invEq e a) (λ i → h (e .fst i))
    (λ j ne → off (e .fst j) (λ p → ne (sym (retEq e j) ∙ cong (invEq e) p))) ∙ cong h (secEq e a)
