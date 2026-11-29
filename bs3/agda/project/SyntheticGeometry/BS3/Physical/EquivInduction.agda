{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.EquivInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma

private
  variable ℓA ℓB ℓP : Level

data-over : {A : Type ℓA} {B : Type ℓB} (e : A ≃ B) (P : B → Type ℓP)
  → ((a : A) → P (e .fst a)) → (b : B) → P b
data-over e P h b = subst P (e .snd .equiv-proof b .fst .snd)
  (h (e .snd .equiv-proof b .fst .fst))

data-over-beta : {A : Type ℓA} {B : Type ℓB} (e : A ≃ B) (P : B → Type ℓP)
  (h : (a : A) → P (e .fst a)) (a : A) → data-over e P h (e .fst a) ≡ h a
data-over-beta e P h a = cong (λ z → subst P (z .snd) (h (z .fst)))
  (e .snd .equiv-proof (e .fst a) .snd (a , refl)) ∙ transportRefl (h a)
