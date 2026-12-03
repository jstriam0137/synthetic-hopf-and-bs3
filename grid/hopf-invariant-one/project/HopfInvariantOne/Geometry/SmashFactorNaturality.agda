{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashFactorNaturality where

-- Full naturality of the existing smash adjunction in its second source
-- factor, with computations on product points. The arrow square is
-- exactly the square used by the actual smash staircase.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; _⋀∙→refl_; ⋀-fun≡)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Geometry.SmashStaircase as Stair

private variable ℓ : Level

precompose-map : {B B' : Pointed ℓ} (v : B →∙ B') (Z : Pointed ℓ)
  → (B' →∙ Z ∙) →∙ (B →∙ Z ∙)
precompose-map v Z .fst q = q ∘∙ v
precompose-map v Z .snd = ΣPathP (refl , sym (lUnit refl))

strict-precompose-map : {B : Pointed ℓ} {T : Type ℓ}
  (v : typ B → T) (Z : Pointed ℓ)
  → ((T , v (pt B)) →∙ Z ∙) →∙ (B →∙ Z ∙)
strict-precompose-map v Z .fst q = (λ b → q .fst (v b)) , q .snd
strict-precompose-map v Z .snd = refl

strict-precompose-agrees : {B : Pointed ℓ} {T : Type ℓ}
  (v : typ B → T) (Z : Pointed ℓ)
  → strict-precompose-map v Z ≡ precompose-map (v , refl) Z
strict-precompose-agrees v Z i .fst q = (λ b → q .fst (v b)) , lUnit (q .snd) i
strict-precompose-agrees v Z i .snd j = (λ _ → pt Z) , lUnit refl (i ∧ ~ j)

strict-restrict : {A B Z : Pointed ℓ} {T : Type ℓ}
  (v : typ B → T) (q : A →∙ ((T , v (pt B)) →∙ Z ∙)) → A →∙ (B →∙ Z ∙)
strict-restrict v q .fst a = (λ b → q .fst a .fst (v b)) , q .fst a .snd
strict-restrict v q .snd i = (λ b → q .snd i .fst (v b)) , q .snd i .snd

strict-restrict-agrees : {A B Z : Pointed ℓ} {T : Type ℓ}
  (v : typ B → T) (q : A →∙ ((T , v (pt B)) →∙ Z ∙))
  → strict-restrict v q ≡ precompose-map (v , refl) Z ∘∙ q
strict-restrict-agrees {Z = Z} v q =
  ΣPathP (refl , rUnit (cong (strict-precompose-map v Z .fst) (q .snd)))
  ∙ cong (_∘∙ q) (strict-precompose-agrees v Z)

strict-smash-factor-agrees : (A : Pointed ℓ) {B : Pointed ℓ} {T : Type ℓ}
  (v : typ B → T)
  → (idfun∙ A ⋀→∙ (v , refl)) ≡ (idfun (typ A) ⋀∙→refl v)
strict-smash-factor-agrees A v = ΣPathP
  ((funExt (⋀-fun≡ _ _ refl (λ _ → refl)
    (λ a → flipSquare (sym (rUnit (push (inl a)))))
    (λ b → flipSquare (sym (rUnit (push (inr (v b)))))))) , refl)

uncurry-strict-factor : {A B Z : Pointed ℓ} {T : Type ℓ}
  (v : typ B → T) (q : A →∙ ((T , v (pt B)) →∙ Z ∙))
  → Smash.uncurry q ∘∙ (idfun (typ A) ⋀∙→refl v)
    ≡ Smash.uncurry (strict-restrict v q)
uncurry-strict-factor v q = ΣPathP
  ((funExt λ
    { (inl tt) → refl
    ; (inr (a , b)) → refl
    ; (push (inl a) i) → refl
    ; (push (inr b) i) → refl
    ; (push (push tt j) i) → refl }) , sym (rUnit refl))

uncurry-factor-strict : {A B Z : Pointed ℓ} {T : Type ℓ}
  (v : typ B → T) (q : A →∙ ((T , v (pt B)) →∙ Z ∙))
  → Smash.uncurry q ∘∙ (idfun∙ A ⋀→∙ (v , refl))
    ≡ Smash.uncurry (precompose-map (v , refl) Z ∘∙ q)
uncurry-factor-strict {A = A} v q =
  cong (Smash.uncurry q ∘∙_) (strict-smash-factor-agrees A v)
  ∙ uncurry-strict-factor v q
  ∙ cong Smash.uncurry (strict-restrict-agrees v q)

uncurry-factor : {A B B' Z : Pointed ℓ}
  (v : B →∙ B') (q : A →∙ (B' →∙ Z ∙))
  → Smash.uncurry q ∘∙ (idfun∙ A ⋀→∙ v)
    ≡ Smash.uncurry (precompose-map v Z ∘∙ q)
uncurry-factor {A = A} {B = B} {B' = B'} {Z = Z} = →∙J
  (λ b' v → (q : A →∙ ((typ B' , b') →∙ Z ∙))
    → Smash.uncurry q ∘∙ (idfun∙ A ⋀→∙ v)
      ≡ Smash.uncurry (precompose-map v Z ∘∙ q))
  uncurry-factor-strict

private
  loops-zero : {T : Type ℓ} {t : T} {p q : t ≡ t}
    → p ≡ refl → q ≡ refl → p ∙ q ≡ refl
  loops-zero p-zero q-zero = cong₂ _∙_ p-zero q-zero ∙ sym (rUnit refl)

strict-restrict-core : {A B Z : Pointed ℓ} {T : Type ℓ}
  (v : typ B → T) (q : A →∙ ((T , v (pt B)) →∙ Z ∙)) (a : typ A) (b : typ B)
  → cong (λ r → r .fst a .fst b) (strict-restrict-agrees v q) ≡ refl
strict-restrict-core {Z = Z} v q a b = cong-∙ (λ r → r .fst a .fst b)
  (ΣPathP (refl , rUnit (cong (strict-precompose-map v Z .fst) (q .snd))))
  (cong (_∘∙ q) (strict-precompose-agrees v Z)) ∙ loops-zero refl refl

uncurry-factor-strict-core : {A B Z : Pointed ℓ} {T : Type ℓ}
  (v : typ B → T) (q : A →∙ ((T , v (pt B)) →∙ Z ∙)) (a : typ A) (b : typ B)
  → cong (λ r → r .fst (inr (a , b))) (uncurry-factor-strict v q) ≡ refl
uncurry-factor-strict-core {A = A} {B = B} {Z = Z} v q a b =
  cong-∙ ev p₁ (p₂ ∙ p₃) ∙ loops-zero refl
    (cong-∙ ev p₂ p₃ ∙ loops-zero refl (strict-restrict-core v q a b))
  where
  ev : (A ⋀∙ B →∙ Z) → typ Z
  ev r = r .fst (inr (a , b))
  p₁ = cong (Smash.uncurry q ∘∙_) (strict-smash-factor-agrees A v)
  p₂ = uncurry-strict-factor v q
  p₃ = cong Smash.uncurry (strict-restrict-agrees v q)

uncurry-factor-strict-computation : {A B Z : Pointed ℓ} {T : Type ℓ}
  (v : typ B → T) (q : A →∙ ((T , v (pt B)) →∙ Z ∙))
  → uncurry-factor (v , refl) q ≡ uncurry-factor-strict v q
uncurry-factor-strict-computation {A = A} {B = B} {Z = Z} {T = T} v q =
  cong (λ e → e q) (JRefl
    (λ t p → (u : A →∙ ((T , t) →∙ Z ∙))
      → Smash.uncurry u ∘∙ (idfun∙ A ⋀→∙ (v , p))
        ≡ Smash.uncurry (precompose-map (v , p) Z ∘∙ u))
    (uncurry-factor-strict v))

uncurry-factor-core : {A B B' Z : Pointed ℓ}
  (v : B →∙ B') (q : A →∙ (B' →∙ Z ∙)) (a : typ A) (b : typ B)
  → cong (λ r → r .fst (inr (a , b))) (uncurry-factor v q) ≡ refl
uncurry-factor-core {A = A} {B = B} {B' = B'} {Z = Z} = →∙J
  (λ b' v → (q : A →∙ ((typ B' , b') →∙ Z ∙)) (a : typ A) (b : typ B)
    → cong (λ r → r .fst (inr (a , b))) (uncurry-factor v q) ≡ refl)
  (λ v q a b → cong (cong (λ r → r .fst (inr (a , b))))
    (uncurry-factor-strict-computation v q) ∙ uncurry-factor-strict-core v q a b)

smash-square-core : {A A' B B' : Pointed ℓ}
  (f : A →∙ A') (v : B →∙ B') (a : typ A) (b : typ B)
  → cong (λ q → q .fst (inr (a , b))) (Stair.smash-square f v) ≡ refl
smash-square-core {A = A} {A' = A'} {B = B} {B' = B'} f v a b =
  cong-∙ ev p₁ (p₂ ∙ p₃ ∙ p₄) ∙ loops-zero refl
    (cong-∙ ev p₂ (p₃ ∙ p₄) ∙ loops-zero refl
      (cong-∙ ev p₃ p₄ ∙ loops-zero refl refl))
  where
  ev : (A ⋀∙ B →∙ A' ⋀∙ B') → typ (A' ⋀∙ B')
  ev q = q .fst (inr (a , b))
  p₁ = sym (⋀→∙-comp (idfun∙ A) f v (idfun∙ B'))
  p₂ = cong₂ _⋀→∙_ (∘∙-idˡ f) (∘∙-idʳ v)
  p₃ = sym (cong₂ _⋀→∙_ (∘∙-idʳ f) (∘∙-idˡ v))
  p₄ = ⋀→∙-comp f (idfun∙ A') (idfun∙ B) v
