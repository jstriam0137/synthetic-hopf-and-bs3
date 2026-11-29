{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Octahedral.FiniteCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; true≢false)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
open import SyntheticGeometry.Octahedral.SignedFlags

-- These are ordinary propositions and ordinary path equalities.  In
-- particular no uniqueness of arbitrary paths or chamber fillers is used.
tag₀ tag₁ : Axis → Bool
tag₀ x₀ = true
tag₀ x₁ = false
tag₀ x₂ = false
tag₁ x₀ = false
tag₁ x₁ = true
tag₁ x₂ = false

neq₀₁ : x₀ ≡ x₁ → Empty.⊥
neq₀₁ p = true≢false (cong tag₀ p)
neq₀₂ : x₀ ≡ x₂ → Empty.⊥
neq₀₂ p = true≢false (cong tag₀ p)
neq₁₂ : x₁ ≡ x₂ → Empty.⊥
neq₁₂ p = true≢false (cong tag₁ p)
neq₁₀ : x₁ ≡ x₀ → Empty.⊥
neq₁₀ p = neq₀₁ (sym p)
neq₂₀ : x₂ ≡ x₀ → Empty.⊥
neq₂₀ p = neq₀₂ (sym p)
neq₂₁ : x₂ ≡ x₁ → Empty.⊥
neq₂₁ p = neq₁₂ (sym p)

other : (m : Axis) → Bool → OtherAxis Axis m
other x₀ false = x₁ , neq₁₀
other x₀ true  = x₂ , neq₂₀
other x₁ false = x₀ , neq₀₁
other x₁ true  = x₂ , neq₂₁
other x₂ false = x₀ , neq₀₂
other x₂ true  = x₁ , neq₁₂

other-index : (m : Axis) → OtherAxis Axis m → Bool
other-index x₀ (x₀ , p) = Empty.rec (p refl)
other-index x₀ (x₁ , p) = false
other-index x₀ (x₂ , p) = true
other-index x₁ (x₀ , p) = false
other-index x₁ (x₁ , p) = Empty.rec (p refl)
other-index x₁ (x₂ , p) = true
other-index x₂ (x₀ , p) = false
other-index x₂ (x₁ , p) = true
other-index x₂ (x₂ , p) = Empty.rec (p refl)

other-section : (m : Axis) (b : Bool) → other-index m (other m b) ≡ b
other-section x₀ false = refl
other-section x₀ true = refl
other-section x₁ false = refl
other-section x₁ true = refl
other-section x₂ false = refl
other-section x₂ true = refl

other-retraction : (m : Axis) (j : OtherAxis Axis m)
  → other m (other-index m j) ≡ j
other-retraction x₀ (x₀ , p) = Empty.rec (p refl)
other-retraction x₀ (x₁ , p) = Σ≡Prop (λ _ → isPropΠ λ _ → Empty.isProp⊥) refl
other-retraction x₀ (x₂ , p) = Σ≡Prop (λ _ → isPropΠ λ _ → Empty.isProp⊥) refl
other-retraction x₁ (x₀ , p) = Σ≡Prop (λ _ → isPropΠ λ _ → Empty.isProp⊥) refl
other-retraction x₁ (x₁ , p) = Empty.rec (p refl)
other-retraction x₁ (x₂ , p) = Σ≡Prop (λ _ → isPropΠ λ _ → Empty.isProp⊥) refl
other-retraction x₂ (x₀ , p) = Σ≡Prop (λ _ → isPropΠ λ _ → Empty.isProp⊥) refl
other-retraction x₂ (x₁ , p) = Σ≡Prop (λ _ → isPropΠ λ _ → Empty.isProp⊥) refl
other-retraction x₂ (x₂ , p) = Empty.rec (p refl)

other-Iso : (m : Axis) → Iso Bool (OtherAxis Axis m)
other-Iso m = iso (other m) (other-index m) (other-retraction m) (other-section m)

other-equiv : (m : Axis) → Bool ≃ OtherAxis Axis m
other-equiv m = isoToEquiv (other-Iso m)

FaceSigns : Type
FaceSigns = Axis → Bool

face : Bool → Bool → Bool → FaceSigns
face a b c x₀ = a
face a b c x₁ = b
face a b c x₂ = c

face-eta : (f : FaceSigns) → face (f x₀) (f x₁) (f x₂) ≡ f
face-eta f i x₀ = f x₀
face-eta f i x₁ = f x₁
face-eta f i x₂ = f x₂

face-Iso : Iso (Bool × Bool × Bool) FaceSigns
Iso.fun face-Iso (a , b , c) = face a b c
Iso.inv face-Iso f = f x₀ , f x₁ , f x₂
Iso.sec face-Iso = face-eta
Iso.ret face-Iso p = refl

choose : {ℓ : Level} {A : Type ℓ} → A → A → Bool → A
choose a b false = a
choose a b true = b

EdgeSigns : Axis → Type
EdgeSigns m = OtherAxis Axis m → Bool

edge-signs : (m : Axis) → Bool → Bool → EdgeSigns m
edge-signs m a b j = choose a b (other-index m j)

edge-eta : (m : Axis) (w : EdgeSigns m)
  → edge-signs m (w (other m false)) (w (other m true)) ≡ w
edge-eta m w = funExt λ j → choose-evaluation j
  ∙ cong w (other-retraction m j)
  where
  choose-evaluation : (j : OtherAxis Axis m)
    → choose (w (other m false)) (w (other m true)) (other-index m j)
      ≡ w (other m (other-index m j))
  choose-evaluation j with other-index m j
  ... | false = refl
  ... | true = refl

edge-Iso : (m : Axis) → Iso (Bool × Bool) (EdgeSigns m)
Iso.fun (edge-Iso m) (a , b) = edge-signs m a b
Iso.inv (edge-Iso m) w = w (other m false) , w (other m true)
Iso.sec (edge-Iso m) = edge-eta m
Iso.ret (edge-Iso x₀) p = refl
Iso.ret (edge-Iso x₁) p = refl
Iso.ret (edge-Iso x₂) p = refl

-- Dependent enumeration principles retain the complete family; they are
-- available for constructor relations and higher-dimensional boundaries.
face-elim : {ℓ : Level} (P : FaceSigns → Type ℓ)
  → ((a b c : Bool) → P (face a b c)) → (f : FaceSigns) → P f
face-elim P d f = subst P (face-eta f) (d (f x₀) (f x₁) (f x₂))

edge-elim : {ℓ : Level} (m : Axis) (P : EdgeSigns m → Type ℓ)
  → ((a b : Bool) → P (edge-signs m a b)) → (w : EdgeSigns m) → P w
edge-elim m P d w = subst P (edge-eta m w)
  (d (w (other m false)) (w (other m true)))
