{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.SmashAxisNull where

-- Computed zero-factor contractions of the strict pointed smash. Their
-- paths on product vertices are the literal left/right axis glues.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀_; _⋀→refl_; _⋀∙→refl_; ⋀-fun≡)

private variable ℓ : Level

axis-square : {Z : Type ℓ} {z w : Z} (p q : z ≡ w) → p ≡ q
  → PathP (λ i → p i ≡ z) refl (sym q)
axis-square {z = z} p q s = subst (λ t → PathP (λ i → t i ≡ z) refl (sym q))
  (sym s) (λ i j → q (i ∧ ~ j))

module Right {A B : Pointed ℓ} {C : Type ℓ} (f : typ A → C) (D : Pointed ℓ) where
  C∙ : Pointed ℓ
  C∙ = C , f (pt A)
  source : A ⋀∙ B →∙ C∙ ⋀∙ D
  source = _⋀∙→refl_ {A = A} {B = B} f (λ _ → pt D)

  null : source ≡ const∙ (A ⋀∙ B) (C∙ ⋀∙ D)
  null = ΣPathP (funExt (⋀-fun≡ {A = A} {B = B}
    (source .fst) (λ _ → pt (C∙ ⋀∙ D)) refl
    (λ xy → sym (push (inl (f (xy .fst)))))
    (λ x i j → push (inl (f x)) (i ∧ ~ j))
    (λ _ → axis-square {Z = C∙ ⋀ D} {z = pt (C∙ ⋀∙ D)} {w = inr (f (pt A) , pt D)} (push (inr (pt D))) (push (inl (f (pt A)))) (λ i → push (push tt (~ i)))))
    , refl)

  at-vertex : (x : typ A) (y : typ B)
    → (λ i → null i .fst (inr (x , y))) ≡ sym (push (inl (f x)))
  at-vertex x y = refl

module Left (C : Pointed ℓ) {A B : Pointed ℓ} {D : Type ℓ} (g : typ B → D) where
  D∙ : Pointed ℓ
  D∙ = D , g (pt B)
  source : A ⋀∙ B →∙ C ⋀∙ D∙
  source = _⋀∙→refl_ {A = A} {B = B} (λ _ → pt C) g

  null : source ≡ const∙ (A ⋀∙ B) (C ⋀∙ D∙)
  null = ΣPathP (funExt (⋀-fun≡ {A = A} {B = B}
    (source .fst) (λ _ → pt (C ⋀∙ D∙)) refl
    (λ xy → sym (push (inr (g (xy .snd)))))
    (λ _ → axis-square {Z = C ⋀ D∙} {z = pt (C ⋀∙ D∙)} {w = inr (pt C , g (pt B))} (push (inl (pt C))) (push (inr (g (pt B)))) (λ i → push (push tt i)))
    (λ y i j → push (inr (g y)) (i ∧ ~ j))) , refl)

  at-vertex : (x : typ A) (y : typ B)
    → (λ i → null i .fst (inr (x , y))) ≡ sym (push (inr (g y)))
  at-vertex x y = refl
