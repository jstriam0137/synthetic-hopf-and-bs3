{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.SmashMapping where

-- An explicit mapping-out equivalence for the pinned pushout smash.
-- Every arm nullhomotopy and their overlap square are retained. The
-- equivalent curried description makes strict source naturality literal.
-- The curried data calculation follows the pinned SmashAdjIso proof.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function hiding (uncurry)
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀∙→refl_; _⋀→∙_; ⋀-fun≡)

private variable ℓ : Level

Data : (A B C : Pointed ℓ) → Type ℓ
Data A B C = Σ[ f ∈ (typ A → typ B → typ C) ]
  Σ[ l ∈ ((a : typ A) → f a (pt B) ≡ pt C) ]
  Σ[ r ∈ ((b : typ B) → f (pt A) b ≡ pt C) ] (l (pt A) ≡ r (pt B))

to-map : (A B C : Pointed ℓ) → Data A B C → A ⋀∙ B →∙ C
to-map A B C (f , l , r , square) .fst (inl tt) = pt C
to-map A B C (f , l , r , square) .fst (inr (a , b)) = f a b
to-map A B C (f , l , r , square) .fst (push (inl a) i) = l a (~ i)
to-map A B C (f , l , r , square) .fst (push (inr b) i) = r b (~ i)
to-map A B C (f , l , r , square) .fst (push (push tt j) i) = square j (~ i)
to-map A B C (f , l , r , square) .snd = refl

to-data : (A B C : Pointed ℓ) → (A ⋀∙ B →∙ C) → Data A B C
to-data A B C F = (λ a b → F .fst (inr (a , b))) ,
  (λ a → cong (F .fst) (sym (push (inl a))) ∙ F .snd) ,
  (λ b → cong (F .fst) (sym (push (inr b))) ∙ F .snd) ,
  (λ j → (λ i → F .fst (push (push tt j) (~ i))) ∙ F .snd)

data-ret : (A B C : Pointed ℓ) (c : Data A B C)
  → to-data A B C (to-map A B C c) ≡ c
data-ret A B C (f , l , r , square) i = f ,
  (λ a → rUnit (l a) (~ i)) , (λ b → rUnit (r b) (~ i)) ,
  (λ j → rUnit (square j) (~ i))

map-sec : (A B C : Pointed ℓ) (F : A ⋀∙ B →∙ C)
  → to-map A B C (to-data A B C F) ≡ F
map-sec A B C = →∙J
  (λ c F → to-map A B (typ C , c) (to-data A B (typ C , c) F) ≡ F)
  (λ F → ΣPathP
    ((funExt λ
      { (inl tt) → refl
      ; (inr (a , b)) → refl
      ; (push (inl a) j) → λ i → rUnit (cong F (sym (push (inl a)))) (~ i) (~ j)
      ; (push (inr b) j) → λ i → rUnit (cong F (sym (push (inr b)))) (~ i) (~ j)
      ; (push (push tt k) j) → λ i → rUnit (λ t → F (push (push tt k) (~ t))) (~ i) (~ j)
      }) , refl))

mappingIso : (A B C : Pointed ℓ) → Iso (Data A B C) (A ⋀∙ B →∙ C)
mappingIso A B C = iso (to-map A B C) (to-data A B C) (map-sec A B C) (data-ret A B C)

CurriedData : (A B C : Pointed ℓ) → Type ℓ
CurriedData A B C = Σ[ f ∈ (typ A → typ B → typ C) ]
  Σ[ l ∈ ((a : typ A) → f a (pt B) ≡ pt C) ]
  Σ[ r ∈ ((b : typ B) → f (pt A) b ≡ pt C) ]
    PathP (λ i → r (pt B) i ≡ pt C) (l (pt A)) refl

curriedRawIso : (A B C : Pointed ℓ) → Iso (A →∙ (B →∙ C ∙)) (CurriedData A B C)
curriedRawIso A B C .Iso.fun u = (λ a b → u .fst a .fst b) ,
  (λ a → u .fst a .snd) , (λ b i → u .snd i .fst b) , (λ i j → u .snd i .snd j)
curriedRawIso A B C .Iso.inv (f , l , r , square) .fst a = f a , l a
curriedRawIso A B C .Iso.inv (f , l , r , square) .snd i = (λ b → r b i) , square i
curriedRawIso A B C .Iso.sec _ = refl
curriedRawIso A B C .Iso.ret _ = refl

curriedDataIso : (A B C : Pointed ℓ) → Iso (A →∙ (B →∙ C ∙)) (Data A B C)
curriedDataIso A B C = compIso (curriedRawIso A B C)
  (Σ-cong-iso-snd λ f → Σ-cong-iso-snd λ l → Σ-cong-iso-snd λ r →
    pathToIso (PathP≡doubleCompPathʳ _ _ _ _
      ∙ cong (l (pt A) ≡_) (sym (compPath≡compPath' (r (pt B)) refl) ∙ sym (rUnit (r (pt B))))))

adjunctionIso : (A B C : Pointed ℓ) → Iso (A →∙ (B →∙ C ∙)) (A ⋀∙ B →∙ C)
adjunctionIso A B C = compIso (curriedDataIso A B C) (mappingIso A B C)

uncurry : {A B C : Pointed ℓ} → (A →∙ (B →∙ C ∙)) → A ⋀∙ B →∙ C
uncurry {A = A} {B = B} {C = C} = Iso.fun (adjunctionIso A B C)

-- Precomposition whose target basepoint is definitionally f(pt A).
strict-precompose : {A B C : Pointed ℓ} {T : Type ℓ}
  (f : typ A → T) → ((T , f (pt A)) →∙ (B →∙ C ∙)) → A →∙ (B →∙ C ∙)
strict-precompose f u .fst a = u .fst (f a)
strict-precompose f u .snd = u .snd

uncurry-strict-precompose : {A B C : Pointed ℓ} {T : Type ℓ}
  (f : typ A → T) (u : (T , f (pt A)) →∙ (B →∙ C ∙))
  → uncurry u ∘∙ (f ⋀∙→refl idfun (typ B)) ≡ uncurry (strict-precompose f u)
uncurry-strict-precompose f u = ΣPathP
  ((funExt λ
    { (inl tt) → refl
    ; (inr (a , b)) → refl
    ; (push (inl a) i) → refl
    ; (push (inr b) i) → refl
    ; (push (push tt j) i) → refl
    }) , sym (rUnit refl))

strict-smash-agrees : {A B : Pointed ℓ} {T : Type ℓ} (f : typ A → T)
  → (_⋀→∙_ {A = A} {B = B} (f , refl) (idfun∙ B))
    ≡ (_⋀∙→refl_ {A = A} {B = B} f (idfun (typ B)))
strict-smash-agrees {A = A} {B = B} f = ΣPathP ((funExt
  (⋀-fun≡ _ _ refl (λ _ → refl)
    (λ a → flipSquare (sym (rUnit (push (inl (f a))))))
    (λ b → flipSquare (sym (rUnit (push (inr b))))))) , refl)

uncurry-precompose : {A A' B C : Pointed ℓ}
  (f : A →∙ A') (u : A' →∙ (B →∙ C ∙))
  → uncurry u ∘∙ (f ⋀→∙ idfun∙ B) ≡ uncurry (u ∘∙ f)
uncurry-precompose {A = A} {A' = A'} {B = B} {C = C} = →∙J
  (λ a' f → (u : (typ A' , a') →∙ (B →∙ C ∙))
    → uncurry u ∘∙ (f ⋀→∙ idfun∙ B) ≡ uncurry (u ∘∙ f))
  (λ f u → cong (uncurry u ∘∙_) (strict-smash-agrees {A = A} {B = B} f)
    ∙ uncurry-strict-precompose {A = A} {B = B} {C = C} f u
    ∙ cong (uncurry {A = A} {B = B} {C = C}) (ΣPathP (refl , lUnit (u .snd))))

uncurry-constant : (A B C : Pointed ℓ)
  → uncurry (const∙ A (B →∙ C ∙)) ≡ const∙ (A ⋀∙ B) C
uncurry-constant A B C = ΣPathP
  ((funExt (⋀-fun≡ _ _ refl (λ _ → refl) (λ _ → refl) (λ _ → refl))) , refl)
