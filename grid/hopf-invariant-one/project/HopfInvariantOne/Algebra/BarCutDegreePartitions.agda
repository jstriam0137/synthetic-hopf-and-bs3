{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.BarCutDegreePartitions where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; +-assoc; inj-m+)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Algebra.AbGroup.Base

Split : ℕ → Type₀
Split n = Σ[ a ∈ ℕ ] Σ[ g ∈ ℕ ] (a + g ≡ n)
sum : (H : AbGroup ℓ-zero) (n : ℕ) → (Split n → H .fst) → H .fst
sum H zero f = f (0 , 0 , refl)
sum H (suc n) f = AbGroupStr._+_ (H .snd) (f (0 , suc n , refl))
  (sum H n (λ { (a , g , p) → f (suc a , g , cong suc p) }))
swap : (a g b h : ℕ) → (a + g) + (b + h) ≡ (a + b) + (g + h)
swap a g b h = sym (+-assoc a g (b + h)) ∙ cong (a +_) (+-assoc g b h ∙ cong (_+ h) (+-comm g b) ∙ sym (+-assoc b g h)) ∙ +-assoc a b (g + h)
module At {i j e t : ℕ} (source : e + t ≡ i + j) (s : Split i) (u : Split j) where
  head = s .fst + u .fst
  tail = s .snd .fst + u .snd .fst
  remainder : e ≡ head → t ≡ tail
  remainder ok = inj-m+ {m = head} (cong (_+ t) (sym ok) ∙ source ∙ cong₂ _+_ (sym (s .snd .snd)) (sym (u .snd .snd))
    ∙ swap (s .fst) (s .snd .fst) (u .fst) (u .snd .fst))
