{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.FiniteDecision where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Data.Empty as Empty
open import SyntheticGeometry.BS3.Octahedral.FiniteCheck using (Fin; fzero; fsuc)
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.Octahedral.FiniteCoordinates using (other-equiv)

Counted : {ℓ : Level} → Type ℓ → Type ℓ
Counted A = PT.∥ (Σ[ n ∈ ℕ ] A ≃ Fin n) ∥₁

map-decision : {ℓ ℓ' : Level} {A : Type ℓ} {B : Type ℓ'}
  → (A → B) → (B → A) → Dec A → Dec B
map-decision f g (yes a) = yes (f a)
map-decision f g (no n) = no (n ∘ g)

finite-Π : {ℓ : Level} (n : ℕ) (P : Fin n → Type ℓ)
  → ((x : Fin n) → Dec (P x)) → Dec ((x : Fin n) → P x)
finite-Π zero P d = yes (λ ())
finite-Π (suc n) P d with d fzero
... | no n₀ = no (λ h → n₀ (h fzero))
... | yes p₀ with finite-Π n (P ∘ fsuc) (d ∘ fsuc)
... | no ns = no (λ h → ns (h ∘ fsuc))
... | yes ps = yes λ { fzero → p₀ ; (fsuc x) → ps x }

counted-Π : {ℓ ℓP : Level} {A : Type ℓ} → Counted A → (P : A → Type ℓP)
  → ((x : A) → isProp (P x)) → ((x : A) → Dec (P x)) → Dec ((x : A) → P x)
counted-Π finite P prop dec = PT.rec (isPropDec (isPropΠ prop))
  (λ { (n , e) → map-decision
    (λ h x → subst P (retEq e x) (h (fst e x)))
    (λ h i → h (invEq e i))
    (finite-Π n (λ i → P (invEq e i)) (λ i → dec (invEq e i))) }) finite

bool-to-fin : Bool → Fin 2
bool-to-fin false = fzero
bool-to-fin true = fsuc fzero
fin-to-bool : Fin 2 → Bool
fin-to-bool fzero = false
fin-to-bool (fsuc fzero) = true
fin-to-bool (fsuc (fsuc ()))
bool-fin-section : (x : Fin 2) → bool-to-fin (fin-to-bool x) ≡ x
bool-fin-section fzero = refl
bool-fin-section (fsuc fzero) = refl
bool-fin-section (fsuc (fsuc ()))
bool-fin-retraction : (x : Bool) → fin-to-bool (bool-to-fin x) ≡ x
bool-fin-retraction false = refl
bool-fin-retraction true = refl
bool-fin : Bool ≃ Fin 2
bool-fin = isoToEquiv (iso bool-to-fin fin-to-bool bool-fin-section bool-fin-retraction)

axis-to-fin : S.Axis → Fin 3
axis-to-fin S.x₀ = fzero
axis-to-fin S.x₁ = fsuc fzero
axis-to-fin S.x₂ = fsuc (fsuc fzero)
fin-to-axis : Fin 3 → S.Axis
fin-to-axis fzero = S.x₀
fin-to-axis (fsuc fzero) = S.x₁
fin-to-axis (fsuc (fsuc fzero)) = S.x₂
fin-to-axis (fsuc (fsuc (fsuc ())))
axis-fin-section : (x : Fin 3) → axis-to-fin (fin-to-axis x) ≡ x
axis-fin-section fzero = refl
axis-fin-section (fsuc fzero) = refl
axis-fin-section (fsuc (fsuc fzero)) = refl
axis-fin-section (fsuc (fsuc (fsuc ())))
axis-fin-retraction : (x : S.Axis) → fin-to-axis (axis-to-fin x) ≡ x
axis-fin-retraction S.x₀ = refl
axis-fin-retraction S.x₁ = refl
axis-fin-retraction S.x₂ = refl
axis-fin : S.Axis ≃ Fin 3
axis-fin = isoToEquiv (iso axis-to-fin fin-to-axis axis-fin-section axis-fin-retraction)

axes-counted : {A : Type} → PT.∥ A ≃ S.Axis ∥₁ → Counted A
axes-counted = PT.map (λ e → 3 , compEquiv e axis-fin)

neg-equiv : {A B : Type} → A ≃ B → (¬ A) ≃ (¬ B)
neg-equiv e = propBiimpl→Equiv (isProp¬ _) (isProp¬ _)
  (λ na b → na (invEq e b)) (λ nb a → nb (fst e a))

other-shape : {A : Type} (e : A ≃ S.Axis) (m : A)
  → S.OtherAxis A m ≃ S.OtherAxis S.Axis (fst e m)
other-shape e m = Σ-cong-equiv e (λ j → neg-equiv (congEquiv e))

others-counted : {A : Type} → PT.∥ A ≃ S.Axis ∥₁ → (m : A) → Counted (S.OtherAxis A m)
others-counted shape m = PT.map (λ e → 2 , compEquiv (other-shape e m)
  (compEquiv (invEquiv (other-equiv (fst e m))) bool-fin)) shape
