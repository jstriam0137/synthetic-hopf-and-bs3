{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarWeight where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (+-assoc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
import HopfInvariantOne.Algebra.ColoredCobarReducedCoupling as Cp

All : {A : Type₀} → (A → Type₀) → List A → Type₀
All P [] = Unit
All P (x ∷ xs) = P x × All P xs

module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → All (λ z → weight z ≡ weight a + weight b) (combine a b))
  (V : AbGroup ℓ-zero) (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) renaming (_+_ to _⊕_)
  module Q = Cp.At A combine V twice
  module B = Q.B
  wt : ∀ {r} → Vec.Vec A r → ℕ
  wt Vec.[] = zero
  wt (a Vec.∷ as) = weight a + wt as

  gate : Bool → V .fst → V .fst
  gate false x = 0g
  gate true x = x
  gate-zero : ∀ u → gate u 0g ≡ 0g
  gate-zero false = refl
  gate-zero true = refl
  gate-add : ∀ u v w → gate u (v ⊕ w) ≡ gate u v ⊕ gate u w
  gate-add false v w = sym (+IdL 0g)
  gate-add true v w = refl

  private
    gate-sum : ∀ {P : A → Type₀} (f g : A → V .fst) (xs : List A) → All P xs
      → (u : Bool) → (∀ z → P z → gate u (f z) ≡ g z) → gate u (Q.sum f xs) ≡ Q.sum g xs
    gate-sum f g [] ok u h = gate-zero u
    gate-sum f g (x ∷ xs) ok u h = gate-add u (f x) (Q.sum f xs) ∙ cong₂ _⊕_ (h x (ok .fst)) (gate-sum f g xs (ok .snd) u h)
    preserve : ∀ {r} a b z (as : Vec.Vec A r) → weight z ≡ weight a + weight b
      → wt (a Vec.∷ b Vec.∷ as) ≡ wt (z Vec.∷ as)
    preserve a b z as p = +-assoc (weight a) (weight b) (wt as) ∙ cong (λ w → w + wt as) (sym p)
    erase-gate : ∀ {m k} (f : B.C m k) u x → gate u (B.erase f x) ≡ B.erase (λ t → gate u (f t)) x
    erase-gate f u (skip x) = erase-gate (λ t → f (skip t)) u x
    erase-gate f u (end x) = refl
    erase-gate f u (more x) = gate-zero u

  norm : ∀ {r} (s : ℕ → Bool) (v : Q.N r) as
    → gate (s (wt as)) (Q.n-step v as) ≡ Q.n-step (λ t → gate (s (wt t)) (v t)) as
  norm s v (a Vec.∷ Vec.[]) = gate-zero (s (weight a + zero))
  norm s v (a Vec.∷ b Vec.∷ as) = gate-add (s (wt (a Vec.∷ b Vec.∷ as)))
    (Q.sum (λ z → v (z Vec.∷ as)) (combine a b)) (Q.n-step (λ ts → v (a Vec.∷ ts)) (b Vec.∷ as))
    ∙ cong₂ _⊕_ (gate-sum {P = λ z → weight z ≡ weight a + weight b} (λ z → v (z Vec.∷ as)) (λ z → gate (s (wt (z Vec.∷ as))) (v (z Vec.∷ as))) (combine a b) (preserves a b)
      (s (wt (a Vec.∷ b Vec.∷ as))) (λ z eq → cong (λ w → gate (s w) (v (z Vec.∷ as))) (preserve a b z as eq)))
      (norm (λ n → s (weight a + n)) (λ ts → v (a Vec.∷ ts)) (b Vec.∷ as))

  color : ∀ {m r} (s : ℕ → Bool) (f : Q.W m r) as x
    → gate (s (wt as)) (Q.c-step f as x) ≡ Q.c-step (λ ts t → gate (s (wt ts)) (f ts t)) as x
  color s f as (skip x) = color s (λ ts t → f ts (skip t)) as x
  color s f as (more x) = color s (λ ts t → f ts (more t)) as x
  color s f (a Vec.∷ Vec.[]) (end x) = gate-zero (s (weight a + zero))
  color s f (a Vec.∷ b Vec.∷ as) (end x) = gate-add (s (wt (a Vec.∷ b Vec.∷ as)))
    (Q.sum (λ z → B.erase (λ t → f (z Vec.∷ as) (end t)) x) (combine a b))
    (Q.c-step (λ ts t → f (a Vec.∷ ts) (end t)) (b Vec.∷ as) x)
    ∙ cong₂ _⊕_ (gate-sum {P = λ z → weight z ≡ weight a + weight b} (λ z → B.erase (λ t → f (z Vec.∷ as) (end t)) x)
      (λ z → B.erase (λ t → gate (s (wt (z Vec.∷ as))) (f (z Vec.∷ as) (end t))) x)
      (combine a b) (preserves a b) (s (wt (a Vec.∷ b Vec.∷ as)))
      (λ z eq → cong (λ w → gate (s w) (B.erase (λ t → f (z Vec.∷ as) (end t)) x)) (preserve a b z as eq)
      ∙ erase-gate (λ t → f (z Vec.∷ as) (end t)) (s (wt (z Vec.∷ as))) x))
      (color (λ n → s (weight a + n)) (λ ts t → f (a Vec.∷ ts) (end t)) (b Vec.∷ as) x)
