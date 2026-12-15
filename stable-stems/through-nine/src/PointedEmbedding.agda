{-# OPTIONS --safe --cubical --guardedness #-}
module PointedEmbedding where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Sigma using (ΣPathIsoPathΣ; Σ-cong-equiv-fst)
open import Cubical.Functions.Embedding using (isEmbedding)

-- Keeping the same dependent coordinate preserves an embedding.
pull : {A B : Type₀} (f : A → B) (P : B → Type₀) → Σ A (P ∘ f) → Σ B P
pull f P u = f (fst u) , snd u

pull-embedding : {A B : Type₀} (f : A → B) (P : B → Type₀) →
  isEmbedding f → isEmbedding (pull f P)
pull-embedding {A} {B} f P e u v = snd (compEquiv
  (isoToEquiv (invIso (ΣPathIsoPathΣ {A = λ _ → A} {B = λ _ → P ∘ f} {x = u} {y = v})))
  (compEquiv (Σ-cong-equiv-fst {B = λ p → PathP (λ i → P (p i)) (snd u) (snd v)}
    (cong f , e (fst u) (fst v)))
    (isoToEquiv (ΣPathIsoPathΣ {A = λ _ → B} {B = λ _ → P}
      {x = pull f P u} {y = pull f P v}))))

based : {X Y : Type₀} (x : X) (f : X → Y) (Z : Pointed₀)
  → ((Y , f x) →∙ Z) → ((X , x) →∙ Z)
based x f Z g = fst g ∘ f , snd g

based-embedding : {X Y : Type₀} (x : X) (f : X → Y) (Z : Pointed₀)
  → isEmbedding (λ (g : Y → typ Z) → g ∘ f)
  → isEmbedding (based x f Z)
based-embedding x f Z = pull-embedding (λ g → g ∘ f) (λ u → u x ≡ pt Z)
