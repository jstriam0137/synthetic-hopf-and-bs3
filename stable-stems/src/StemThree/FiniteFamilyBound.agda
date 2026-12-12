{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemThree.FiniteFamilyBound where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.HLevels using (isPropΠ2)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as PT

Labels : {X : Type₀} {l : ℕ} → ℕ → (Fin l → X) → Type₀
Labels {l = l} m f = Σ[ label ∈ (Fin l → Fin m) ]
  ((i j : Fin l) → label i ≡ label j → f i ≡ f j)

ImageBound : {A B : Type₀} → ℕ → (A → B) → Type₀
ImageBound {A = A} m h = (l : ℕ) (f : Fin l → A) → PT.∥ Labels m (h ∘ f) ∥₁

Bound : ℕ → Type₀ → Type₀
Bound m X = ImageBound m (idfun X)

isPropImageBound : {A B : Type₀} (m : ℕ) (h : A → B) → isProp (ImageBound m h)
isPropImageBound m h = isPropΠ2 λ _ _ → PT.squash₁

isPropBound : (m : ℕ) (X : Type₀) → isProp (Bound m X)
isPropBound m X = isPropImageBound m (idfun X)

private
  cons : {l : ℕ} {P : Fin (suc l) → Type₀} → P fzero →
    ((i : Fin l) → P (fsuc i)) → (i : Fin (suc l)) → P i
  cons a f (zero , tt) = a
  cons a f (suc i , p) = f (i , p)

finite-choice : {l : ℕ} {P : Fin l → Type₀} →
  ((i : Fin l) → PT.∥ P i ∥₁) → PT.∥ ((i : Fin l) → P i) ∥₁
finite-choice {zero} each = PT.∣ (λ ()) ∣₁
finite-choice {suc l} each = PT.rec2 PT.squash₁
  (λ a rest → PT.∣ cons a rest ∣₁) (each fzero) (finite-choice (each ∘ fsuc))

-- A finite family can be lifted one member at a time under truncation.
image-via : {A B C : Type₀} {m : ℕ} (h : A → B) (k : C → B) →
  ((a : A) → PT.∥ Σ[ c ∈ C ] k c ≡ h a ∥₁) →
  ImageBound m k → ImageBound m h
image-via {A} {B} {C} {m} h k lifting bounded l f =
  PT.rec PT.squash₁ choose (finite-choice (lifting ∘ f))
  where
  choose : ((i : Fin l) → Σ[ c ∈ C ] k c ≡ h (f i)) → PT.∥ Labels m (h ∘ f) ∥₁
  choose preimages = PT.map (λ { (label , control) → label , λ i j p →
    sym (snd (preimages i)) ∙ control i j p ∙ snd (preimages j) })
    (bounded l (λ i → fst (preimages i)))

image-postcompose : {A B C : Type₀} {m : ℕ} (h : A → B) (k : B → C) →
  ImageBound m h → ImageBound m (k ∘ h)
image-postcompose h k bounded l f = PT.map
  (λ { (label , control) → label , λ i j p → cong k (control i j p) }) (bounded l f)

source-bound : {A B : Type₀} {m : ℕ} (h : A → B) → Bound m A → ImageBound m h
source-bound {A} h = image-postcompose (idfun A) h

image-surjection : {A B : Type₀} {m : ℕ} (h : A → B) →
  isSurjection h → ImageBound m h → Bound m B
image-surjection {B = B} h onto = image-via (idfun B) h onto

surjection-bound : {A B : Type₀} {m : ℕ} (h : A → B) →
  isSurjection h → Bound m A → Bound m B
surjection-bound h onto bounded = image-surjection h onto (source-bound h bounded)

precompose-surjection : {A B C : Type₀} {m : ℕ} (h : A → B) (e : C → A) →
  isSurjection e → ImageBound m (h ∘ e) → ImageBound m h
precompose-surjection h e onto = image-via h (h ∘ e)
  (λ a → PT.map (λ { (c , p) → c , cong h p }) (onto a))

pair-label : {m n : ℕ} → Fin m × Fin n → Fin (m · n)
pair-label = Iso.fun Iso-Fin×Fin-Fin·

pair-label-injective : {m n : ℕ} {a b : Fin m × Fin n} →
  pair-label a ≡ pair-label b → a ≡ b
pair-label-injective {m} {n} {a} {b} p =
  sym (Iso.ret Iso-Fin×Fin-Fin· a) ∙ cong (Iso.inv Iso-Fin×Fin-Fin·) p
    ∙ Iso.ret Iso-Fin×Fin-Fin· b
