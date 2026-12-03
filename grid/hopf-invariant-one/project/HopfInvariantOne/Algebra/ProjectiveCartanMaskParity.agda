{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Algebra.ProjectiveCartanMaskParity where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; true≢false; false≢true)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; head; tail)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep using (Choices; Heights; cost; apply)

total : (n : ℕ) → (Choices n → Bool) → Bool
total zero f = f []
total (suc n) f = total n (λ bs → f (true ∷ bs)) ⊕ total n (λ bs → f (false ∷ bs))

congruent : ∀ n (f g : Choices n → Bool) → (∀ bs → f bs ≡ g bs) → total n f ≡ total n g
congruent zero f g p = p []
congruent (suc n) f g p = cong₂ _⊕_ (congruent n _ _ (λ bs → p (true ∷ bs))) (congruent n _ _ (λ bs → p (false ∷ bs)))

empty : ∀ n (f : Choices n → Bool) → (∀ bs → f bs ≡ false) → total n f ≡ false
empty zero f p = p []
empty (suc n) f p = cong₂ _⊕_ (empty n _ (λ bs → p (true ∷ bs))) (empty n _ (λ bs → p (false ∷ bs)))

unique : ∀ {n} (bs : Choices n) (f : Choices n → Bool) → f bs ≡ true →
  (∀ cs → ¬ (cs ≡ bs) → f cs ≡ false) → total n f ≡ true
unique [] f yes-bit off = yes-bit
unique {suc n} (true ∷ bs) f yes-bit off = cong₂ _⊕_
  (unique bs _ yes-bit (λ cs ne → off (true ∷ cs) (λ p → ne (cong tail p))))
  (empty n _ (λ cs → off (false ∷ cs) (λ p → false≢true (cong head p))))
unique {suc n} (false ∷ bs) f yes-bit off = cong₂ _⊕_
  (empty n _ (λ cs → off (true ∷ cs) (λ p → true≢false (cong head p))))
  (unique bs _ yes-bit (λ cs ne → off (false ∷ cs) (λ p → ne (cong tail p))))

gate : ℕ → ℕ → Bool → Bool
gate u i b with discreteℕ u i
... | yes eq = b
... | no neq = false

on : ∀ u i b → u ≡ i → gate u i b ≡ b
on u i b p with discreteℕ u i
... | no neq = Empty.rec (neq p)
... | yes eq = refl

off : ∀ u i b → ¬ (u ≡ i) → gate u i b ≡ false
off u i b ne with discreteℕ u i
... | no neq = refl
... | yes eq = Empty.rec (ne eq)

step : ∀ {n} → ℕ → Heights n → (Heights n → Bool) → Bool
step {n} i xs f = total n λ bs → gate (cost xs bs) i (f (apply xs bs))
